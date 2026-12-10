import StanleyConj.GeoKWalls
import StanleyConj.GeoTwo
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# (KW4): the reverse walls for the `K`-polynomials

The reverse walls (KW4) of `GeoKWalls.lean`: `kwall_N_reverse` and `kwall_P_reverse`. For
`n = m + 1 ≥ 3` and the box `(a, c)`, modulo `1 - e^{t_ac - β}`, the `K`-polynomial of `𝒩_n` (resp.
`𝒫_n`) is the product of `1 - e^{t_ij}` over the cross of `(a, c)` times that of `𝒩_{n-1}` (resp.
`𝒫_{n-1}`).

**Sources.** `stanley/hidden_structure_2/positivity_notes.md` §17 (final, 6 December 2026),
Proposition 17.3, (KW4), and Lemma 12.2, ours and unpublished.

Proof. Lemma 17.1 (`kPush_slice`) at the entry `B_ca` of `B` dual to `A_ac` (the point
`(0, E′)`, with `E′` the matrix unit with entry `1` at `(c, a)`, lies in `𝒩_n`, and `(0, E′, 0)` in
`𝒫_n` for `n ≥ 3`, since `𝒫 ∩ {B_p = 0}` is the set of `(A, B) ∈ 𝒩` with `rank B ≤ n - 2`). Here
`𝒩_n`, `𝒫_n` are `𝒩`, `𝒫` of `GeoVarieties.lean` for matrices of size `n`. The positive
homomorphism on the slice, `psiVal`, is twice the homomorphism `γ′` given after Lemma 12.1 of
`positivity_notes.md` for the reverse wall, when `row_i` is identified with `-z^r_i` and `col_j`
with `z^c_j`. Lemma 12.2:
write `B = L (1 ⊕ B̃) R` with `L`, `R` unipotent, their off-diagonal entries the other entries `v` of
column `a` and `u` of row `c` of `B`, `B̃ = B″ - v uᵀ`, and `A′ = R A L`. The map
`(u, v, B″, A) ↦ (u, v, B̃, A′)` is an automorphism of the slice space that commutes with the kernel
of `t_ac - β`, and maps the slice of `𝒩_n` onto `ℂ^{2(n-1)} × {0} × 𝒩_{n-1}` (row `a` and column
`c` of `A′` vanish, `(Ã, B̃) ∈ 𝒩_{n-1}`), and the slice of `𝒫_n` onto the same with `𝒫_{n-1}` after
`B_p ↦ (-1)^{a+c} B_p`. The slice is reduced (its ring is a subring of `(ℂ[z]/I)[z_m^{-1}]`), so
the automorphism maps the ideal of one onto the ideal of the other. Here `Ã` is `A′` without row
`a` and column `c`. Then (K3), (K2) and (K1), the facts of `positivity_notes.md` §17 on graded
automorphisms (`hilb_map_algEquiv`), products (`ProductAux.hilb_extSum_conv`) and nonzerodivisors
(`kPoly_sup_span`). The pivot hook of the smaller lattice is `hookLp + β - t_ac`, which is
`hookLp` modulo `t_ac - β`.

In Lean (namespace `Geo.KWReverse`): `sliceIdeal_vanishingIdeal` identifies the slice ideal with
the vanishing ideal of the slice of `𝒩_n`, and of the slice of
`D₀ = {(adj(B)/B_p, B, B_p) : det B = 0, B_p ≠ 0}` for `𝒫_n` (`Pideal_eq_vanishing`, Remark 17.4).
`N_iff` and `P_iff` are Lemma 12.2 on points, `PsiN` and `PsiP` are the automorphism `Φ`, and
`vanishingIdeal_prodSet` writes the ideal of `ℂ^{2(n-1)} × {0} × Z` as an `extSum`. Then
`hilb_map_equiv` (K3), `ProductAux.hilb_extSum_conv` (K2), `kPoly_ker_graph`, and the embedding
`skipW` of the smaller lattice (`kPoly_comp_inj`). The sign `(-1)^{a+c}` of `B_p` is `sgn`.
-/

open MvPolynomial

namespace Geo

noncomputable section

namespace KWReverse

open Matrix

section Slice

variable {σ : Type*} [DecidableEq σ]

/-- The point of `ℂ^σ` with `z_m = 1` and the other coordinates `v`. -/
def extOne (m : σ) (v : {x : σ // x ≠ m} → ℂ) : σ → ℂ :=
  fun x => if h : x = m then 1 else v ⟨x, h⟩

theorem eval_sliceMap (m : σ) (v : {x : σ // x ≠ m} → ℂ) (f : MvPolynomial σ ℂ) :
    eval v (sliceMap m f) = eval (extOne m v) f := by
  have h : (eval v).comp (sliceMap m).toRingHom = eval (extOne m v) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [sliceMap]
    · intro x
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        sliceMap, aeval_X, eval_X, extOne]
      split_ifs <;> simp
  exact RingHom.congr_fun h f

theorem sliceMap_X_self (m : σ) : sliceMap m (X m) = 1 := by
  simp [sliceMap]

/-- The substitution `z_m ↦ 1` is the identity on the polynomials in the coordinates `x ≠ m`. -/
theorem sliceMap_rename (m : σ) (g : MvPolynomial {x : σ // x ≠ m} ℂ) :
    sliceMap m (rename Subtype.val g) = g := by
  have h : (sliceMap m).comp (rename Subtype.val) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [sliceMap, x.2]
  exact AlgHom.congr_fun h g

omit [DecidableEq σ] in
/-- Evaluation of a polynomial, homogeneous of degree `e` for the grading `k`, at the point
scaled by `s ^ k`. -/
theorem eval_scale {k : σ → ℕ} {p : MvPolynomial σ ℂ} {e : ℕ}
    (hp : IsWeightedHomogeneous k p e) (s : ℂ) (x : σ → ℂ) :
    eval (fun y => s ^ k y * x y) p = s ^ e * eval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hp (mem_support_iff.mp hd)
  simp only [eval_monomial, Finsupp.prod]
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  simp only [mul_comm (k _) (d _)]
  ring

/-- **The slice of a vanishing ideal.** If `Z` is stable under the scalings `z_y ↦ s^{k y} z_y`,
`s ≠ 0`, with `k m = 1`, then the image of the vanishing ideal of `Z` under `z_m ↦ 1` is the
vanishing ideal of the slice `{v : e_m + v ∈ Z}`. -/
theorem sliceIdeal_vanishingIdeal (m : σ) (k : σ → ℕ) (hk : k m = 1) (Z : Set (σ → ℂ))
    (hZ : ∀ x ∈ Z, ∀ s : ℂ, s ≠ 0 → (fun y => s ^ k y * x y) ∈ Z) :
    sliceIdeal m (vanishingIdeal ℂ Z) = vanishingIdeal ℂ {v | extOne m v ∈ Z} := by
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr fun f hf => ?_
    rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
    intro v hv
    rw [aeval_eq_eval, eval_sliceMap]
    exact (mem_vanishingIdeal_iff.mp hf) _ hv
  · intro g hg
    rw [mem_vanishingIdeal_iff] at hg
    set F : MvPolynomial σ ℂ := rename Subtype.val g with hF
    have hfin := weightedHomogeneousComponent_finsupp (w := k) F
    set E := hfin.toFinset
    set N : ℕ := E.sup id
    have hNE : ∀ e ∈ E, e ≤ N := fun e he => Finset.le_sup (f := id) he
    have hsumF : ∑ e ∈ E, weightedHomogeneousComponent k e F = F := by
      rw [← finsum_eq_sum_of_support_subset _ (Set.Finite.coe_toFinset hfin).symm.subset,
        sum_weightedHomogeneousComponent]
    set f : MvPolynomial σ ℂ := ∑ e ∈ E, X m ^ (N - e) * weightedHomogeneousComponent k e F
    have hslice : sliceMap m (X m * f) = g := by
      rw [_root_.map_mul, sliceMap_X_self, one_mul, map_sum]
      simp only [_root_.map_mul, _root_.map_pow, sliceMap_X_self, one_pow, one_mul]
      rw [← map_sum, hsumF, hF, sliceMap_rename]
    rw [← hslice]
    refine Ideal.mem_map_of_mem _ (mem_vanishingIdeal_iff.mpr fun x hx => ?_)
    rw [_root_.map_mul, aeval_eq_eval, eval_X]
    by_cases hxm : x m = 0
    · rw [hxm, zero_mul]
    · set s := x m
      set y : σ → ℂ := fun z => s⁻¹ ^ k z * x z
      have hy : y ∈ Z := hZ x hx _ (inv_ne_zero hxm)
      have hym : y m = 1 := by simp [y, hk, s, inv_mul_cancel₀ hxm]
      have hxy : x = fun z => s ^ k z * y z := by
        funext z
        simp only [y, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hxm, one_pow, one_mul]
      have hext : extOne m (fun v => y v.1) = y := by
        funext z
        by_cases hz : z = m
        · subst hz; simp [extOne, hym]
        · simp [extOne, hz]
      have hyF : eval y F = 0 := by
        rw [hF, eval_rename]
        exact hg _ (by rw [Set.mem_setOf_eq]; convert hy; exact hext)
      have : eval x f = s ^ N * eval y F := by
        conv_rhs => rw [← hsumF]
        rw [map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [_root_.map_mul, _root_.map_pow, eval_X, hxy,
          eval_scale (weightedHomogeneousComponent_isWeightedHomogeneous e F)]
        show (s ^ k m * y m) ^ (N - e) * _ = _
        rw [hym, hk, pow_one, mul_one, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hNE e he)]
      rw [this, hyF, mul_zero, mul_zero]

end Slice

section Transport

variable {τ τ' : Type*}

/-- Evaluation after a substitution `aeval P` is evaluation at the point `y ↦ eval x (P y)`. -/
theorem eval_aeval (P : τ' → MvPolynomial τ ℂ) (x : τ → ℂ) (f : MvPolynomial τ' ℂ) :
    eval x (aeval P f) = eval (fun y => eval x (P y)) f := by
  have h : (eval x).comp (aeval P).toRingHom = eval (fun y => eval x (P y)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro y; simp
  exact RingHom.congr_fun h f

/-- The image of a vanishing ideal under an automorphism given by substitutions. -/
theorem map_vanishingIdeal (Ψ : MvPolynomial τ' ℂ ≃ₐ[ℂ] MvPolynomial τ ℂ)
    (π : (τ → ℂ) → (τ' → ℂ)) (hπ : ∀ x f, eval x (Ψ f) = eval (π x) f)
    (π' : (τ' → ℂ) → (τ → ℂ)) (hπ' : ∀ y g, eval y (Ψ.symm g) = eval (π' y) g)
    (T : Set (τ' → ℂ)) :
    (vanishingIdeal ℂ T).map Ψ = vanishingIdeal ℂ (π ⁻¹' T) := by
  have h1 : ∀ x, π' (π x) = x := by
    intro x; funext s
    have := hπ x (Ψ.symm (X s))
    rw [AlgEquiv.apply_symm_apply, eval_X, hπ'] at this
    rw [this, eval_X]
  have h2 : ∀ y, π (π' y) = y := by
    intro y; funext s
    have := hπ' y (Ψ (X s))
    rw [AlgEquiv.symm_apply_apply, eval_X, hπ] at this
    rw [this, eval_X]
  ext g
  rw [Ideal.mem_map_of_equiv, mem_vanishingIdeal_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩ x hx
    rw [aeval_eq_eval, hπ]
    exact (mem_vanishingIdeal_iff.mp hf) _ hx
  · intro hg
    refine ⟨Ψ.symm g, mem_vanishingIdeal_iff.mpr fun y hy => ?_, Ψ.apply_symm_apply g⟩
    rw [aeval_eq_eval, hπ']
    exact hg _ (by rw [Set.mem_preimage, h2]; exact hy)

end Transport

section Graded

variable {τ τ' G : Type*}

/-- An algebra map that sends homogeneous polynomials to homogeneous polynomials of the same
degree commutes with the homogeneous components. -/
theorem map_weightedHomogeneousComponent (w : τ → G →₀ ℤ) (w' : τ' → G →₀ ℤ)
    (φ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial τ' ℂ)
    (hφ : ∀ γ f, IsWeightedHomogeneous w f γ → IsWeightedHomogeneous w' (φ f) γ)
    (f : MvPolynomial τ ℂ) (γ : G →₀ ℤ) :
    weightedHomogeneousComponent w' γ (φ f) = φ (weightedHomogeneousComponent w γ f) := by
  classical
  have hfin := weightedHomogeneousComponent_finsupp (w := w) f
  conv_lhs => rw [← sum_weightedHomogeneousComponent w f,
    finsum_eq_sum_of_support_subset _ (Set.Finite.coe_toFinset hfin).symm.subset]
  rw [map_sum, map_sum]
  by_cases hγ : γ ∈ hfin.toFinset
  · rw [Finset.sum_eq_single γ]
    · exact IsWeightedHomogeneous.weightedHomogeneousComponent_same
        (hφ _ _ (weightedHomogeneousComponent_isWeightedHomogeneous γ f))
    · intro δ _ hδ
      exact IsWeightedHomogeneous.weightedHomogeneousComponent_ne _
        (hφ _ _ (weightedHomogeneousComponent_isWeightedHomogeneous δ f)) (Ne.symm hδ)
    · intro h; exact absurd hγ h
  · rw [Finset.sum_eq_zero]
    · have : weightedHomogeneousComponent w γ f = 0 := by
        simpa using mt (Set.Finite.mem_toFinset hfin).mpr hγ
      rw [this, map_zero]
    · intro δ hδ
      exact IsWeightedHomogeneous.weightedHomogeneousComponent_ne _
        (hφ _ _ (weightedHomogeneousComponent_isWeightedHomogeneous δ f))
        (fun h => hγ (h ▸ hδ))

/-- The kernel of a graded algebra map is homogeneous. -/
theorem isHomogeneous_ker (w : τ → G →₀ ℤ) (w' : τ' → G →₀ ℤ)
    (φ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial τ' ℂ)
    (hφ : ∀ γ f, IsWeightedHomogeneous w f γ → IsWeightedHomogeneous w' (φ f) γ) :
    IsHomogeneousIdeal w (RingHom.ker φ) := by
  intro f hf γ
  rw [RingHom.mem_ker] at hf ⊢
  rw [← map_weightedHomogeneousComponent w w' φ hφ, hf]
  simp

/-- The image of a homogeneous ideal under a graded isomorphism is homogeneous. -/
theorem isHomogeneous_map_equiv (w : τ → G →₀ ℤ) (w' : τ' → G →₀ ℤ)
    (φ : MvPolynomial τ ℂ ≃ₐ[ℂ] MvPolynomial τ' ℂ)
    (hφ : ∀ γ f, IsWeightedHomogeneous w f γ → IsWeightedHomogeneous w' (φ f) γ)
    (I : Ideal (MvPolynomial τ ℂ)) (hI : IsHomogeneousIdeal w I) :
    IsHomogeneousIdeal w' (I.map φ) := by
  intro f hf γ
  rw [Ideal.mem_map_of_equiv] at hf ⊢
  obtain ⟨g, hg, rfl⟩ := hf
  exact ⟨_, hI g hg γ,
    (map_weightedHomogeneousComponent w w' φ.toAlgHom hφ g γ).symm⟩

/-- A graded isomorphism maps the degree-`γ` piece onto the degree-`γ` piece. -/
theorem map_gradedPiece (w : τ → G →₀ ℤ) (w' : τ' → G →₀ ℤ)
    (φ : MvPolynomial τ ℂ ≃ₐ[ℂ] MvPolynomial τ' ℂ)
    (hφ : ∀ γ f, IsWeightedHomogeneous w f γ → IsWeightedHomogeneous w' (φ f) γ)
    (hφ' : ∀ γ f, IsWeightedHomogeneous w' f γ → IsWeightedHomogeneous w (φ.symm f) γ)
    (γ : G →₀ ℤ) :
    (gradedPiece w γ).map φ.toLinearEquiv.toLinearMap = gradedPiece w' γ := by
  ext f
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply,
    mem_weightedHomogeneousSubmodule]
  constructor
  · rintro ⟨g, hg, rfl⟩; exact hφ _ _ hg
  · intro hf; exact ⟨φ.symm f, hφ' _ _ hf, φ.apply_symm_apply f⟩

/-- **(K3)**, for an isomorphism between two polynomial rings: a graded isomorphism preserves
the Hilbert function. -/
theorem hilb_map_equiv (w : τ → G →₀ ℤ) (w' : τ' → G →₀ ℤ)
    (φ : MvPolynomial τ ℂ ≃ₐ[ℂ] MvPolynomial τ' ℂ)
    (hφ : ∀ γ f, IsWeightedHomogeneous w f γ → IsWeightedHomogeneous w' (φ f) γ)
    (hφ' : ∀ γ f, IsWeightedHomogeneous w' f γ → IsWeightedHomogeneous w (φ.symm f) γ)
    (I : Ideal (MvPolynomial τ ℂ)) (γ : G →₀ ℤ) :
    hilb w' (I.map φ) γ = hilb w I γ := by
  set P := gradedPiece w γ
  set P' := gradedPiece w' γ
  have hPP := map_gradedPiece w w' φ hφ hφ' γ
  let e : P ≃ₗ[ℂ] P' :=
    (φ.toLinearEquiv.submoduleMap P).trans (LinearEquiv.ofEq _ _ hPP)
  have he : ∀ x : P, (e x : MvPolynomial τ' ℂ) = φ x := fun x => rfl
  let Q := (I.restrictScalars ℂ).comap P.subtype
  let Q' := ((I.map φ).restrictScalars ℂ).comap P'.subtype
  have hQ : Q.map (e : P →ₗ[ℂ] P') = Q' := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.restrictScalars_mem, LinearEquiv.coe_coe, Q, Q']
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [he]
      exact Ideal.mem_map_of_mem _ hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [Ideal.mem_map_of_equiv] at hy
      obtain ⟨g, hg, hgy⟩ := hy
      have : ((e.symm y : P) : MvPolynomial τ ℂ) = g := by
        apply φ.injective
        rw [← he, e.apply_symm_apply, hgy]
      rw [this]; exact hg
  unfold hilb
  exact (Submodule.Quotient.equiv Q Q' e hQ).finrank_eq.symm

end Graded

section Coarsen

variable {τ G G' : Type*}

theorem finrank_quot_congr {M : Type*} [AddCommGroup M] [Module ℂ M] {P P' : Submodule ℂ M}
    (h : P = P') (J : Submodule ℂ M) :
    Module.finrank ℂ (P ⧸ J.comap P.subtype) =
      Module.finrank ℂ (P' ⧸ J.comap P'.subtype) := by
  subst h; rfl

/-- For a homomorphism `f` of grading groups, the weight of an exponent `d` for the weights `f ∘ w`
is `f` of its weight for `w`. -/
theorem weight_comp (f : (G →₀ ℤ) →+ (G' →₀ ℤ)) (w : τ → G →₀ ℤ)
    (d : τ →₀ ℕ) :
    Finsupp.weight (fun x => f (w x)) d = f (Finsupp.weight w d) := by
  simp [Finsupp.weight_apply, Finsupp.sum, map_sum, map_nsmul]

theorem hilb_comp_inj (f : (G →₀ ℤ) →+ (G' →₀ ℤ)) (hf : Function.Injective f)
    (w : τ → G →₀ ℤ) (I : Ideal (MvPolynomial τ ℂ)) (γ : G →₀ ℤ) :
    hilb (fun x => f (w x)) I (f γ) = hilb w I γ := by
  have h : gradedPiece (fun x => f (w x)) (f γ) = gradedPiece w γ := by
    ext p
    simp only [mem_weightedHomogeneousSubmodule, IsWeightedHomogeneous, weight_comp, hf.eq_iff]
  unfold hilb
  exact finrank_quot_congr h _

theorem hilb_comp_not_range (f : (G →₀ ℤ) →+ (G' →₀ ℤ)) (w : τ → G →₀ ℤ)
    (I : Ideal (MvPolynomial τ ℂ)) (δ : G' →₀ ℤ) (hδ : δ ∉ Set.range f) :
    hilb (fun x => f (w x)) I δ = 0 := by
  have h : gradedPiece (fun x => f (w x)) δ = ⊥ := by
    ext p
    simp only [mem_weightedHomogeneousSubmodule, IsWeightedHomogeneous, weight_comp,
      Submodule.mem_bot]
    constructor
    · intro hp
      ext d
      by_contra hd
      exact hδ ⟨_, hp hd⟩
    · rintro rfl d hd
      simp at hd
  unfold hilb
  rw [finrank_quot_congr h]
  haveI : Subsingleton ((⊥ : Submodule ℂ (MvPolynomial τ ℂ)) ⧸
      (I.restrictScalars ℂ).comap (⊥ : Submodule ℂ (MvPolynomial τ ℂ)).subtype) := by
    constructor
    intro x y
    induction x using Submodule.Quotient.induction_on
    induction y using Submodule.Quotient.induction_on
    congr 1
    exact Subsingleton.elim _ _
  exact Module.finrank_zero_of_subsingleton

variable [Fintype τ]

/-- For an injective homomorphism `f` of grading groups, the `K`-polynomial of `I` for the weights
`f ∘ w` takes at `f γ` the value of the `K`-polynomial of `I` for `w` at `γ`. -/
theorem kPoly_comp_inj (f : (G →₀ ℤ) →+ (G' →₀ ℤ)) (hf : Function.Injective f)
    (w : τ → G →₀ ℤ) (I : Ideal (MvPolynomial τ ℂ)) (γ : G →₀ ℤ) :
    kPoly (fun x => f (w x)) I (f γ) = kPoly w I γ := by
  unfold kPoly
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← map_sum, ← map_sub, hilb_comp_inj f hf]

/-- For a homomorphism `f` of grading groups, the `K`-polynomial of `I` for the weights `f ∘ w`
vanishes at every degree `δ` outside the image of `f`. -/
theorem kPoly_comp_not_range (f : (G →₀ ℤ) →+ (G' →₀ ℤ)) (w : τ → G →₀ ℤ)
    (I : Ideal (MvPolynomial τ ℂ)) (δ : G' →₀ ℤ) (hδ : δ ∉ Set.range f) :
    kPoly (fun x => f (w x)) I δ = 0 := by
  unfold kPoly
  refine Finset.sum_eq_zero fun T _ => ?_
  rw [← map_sum, hilb_comp_not_range f w I _ ?_, Nat.cast_zero, mul_zero]
  rintro ⟨γ, hγ⟩
  exact hδ ⟨γ + ∑ m ∈ T, w m, by rw [map_add, hγ, sub_add_cancel]⟩

end Coarsen

section Rename

variable {τ τ' G : Type*}

/-- For a bijection `e : τ ≃ τ'` of coordinates, a polynomial homogeneous of degree `γ` for the
weights `W ∘ e` is sent by the renaming `e` to a polynomial homogeneous of degree `γ` for `W`. -/
theorem isWH_rename_equiv (e : τ ≃ τ') (W : τ' → G →₀ ℤ) (γ : G →₀ ℤ)
    (p : MvPolynomial τ ℂ) (hp : IsWeightedHomogeneous (fun x => W (e x)) p γ) :
    IsWeightedHomogeneous W (renameEquiv ℂ e p) γ :=
  ProductAux.isWeightedHomogeneous_rename W e hp

theorem isWH_rename_equiv_symm (e : τ ≃ τ') (W : τ' → G →₀ ℤ) (γ : G →₀ ℤ)
    (p : MvPolynomial τ' ℂ) (hp : IsWeightedHomogeneous W p γ) :
    IsWeightedHomogeneous (fun x => W (e x)) ((renameEquiv ℂ e).symm p) γ := by
  rw [renameEquiv_symm]
  apply ProductAux.isWeightedHomogeneous_rename
  convert hp using 2
  funext x; simp

theorem hilb_map_rename (e : τ ≃ τ') (W : τ' → G →₀ ℤ)
    (I : Ideal (MvPolynomial τ ℂ)) :
    hilb W (I.map (renameEquiv ℂ e)) = hilb (fun x => W (e x)) I := by
  funext γ
  exact hilb_map_equiv _ W _ (isWH_rename_equiv e W) (isWH_rename_equiv_symm e W) I γ

variable [Fintype τ] [Fintype τ']

/-- For a bijection `e : τ ≃ τ'` of coordinates, the `K`-polynomial for the weights `W` of the image
of `I` under the renaming `e` is the `K`-polynomial of `I` for the weights `W ∘ e`. -/
theorem kPoly_map_rename (e : τ ≃ τ') (W : τ' → G →₀ ℤ)
    (I : Ideal (MvPolynomial τ ℂ)) :
    kPoly W (I.map (renameEquiv ℂ e)) = kPoly (fun x => W (e x)) I := by
  funext γ
  unfold kPoly
  rw [hilb_map_rename]
  refine Finset.sum_nbij' (fun T => T.map e.symm.toEmbedding) (fun T => T.map e.toEmbedding)
    (by simp) (by simp) (fun T _ => ?_) (fun T _ => ?_) (fun T _ => ?_)
  · ext x; simp
  · ext x; simp
  · simp [Finset.sum_map]

end Rename

section Sums

variable {n n' : ℕ}

/-- `kSumAt ρ w I = Σ_δ (kPush ρ w I)(δ) e^δ`. -/
theorem kSumAt_eq {σ' : Type*} [Fintype σ'] [DecidableEq σ'] (ρ : Wt n →+ Wt n')
    (w : σ' → Wt n) (I : Ideal (MvPolynomial σ' ℂ))
    (hfin : (Function.support (kPoly w I)).Finite) :
    kSumAt ρ w I = ∑ᶠ δ, (kPush ρ w I δ : SymFrac n') * expW δ := by
  classical
  set S := hfin.toFinset
  have hS : Function.support (kPoly w I) ⊆ S := by simp [S]
  have hK : ∀ δ, kPush ρ w I δ = ∑ γ ∈ S.filter (fun γ => ρ γ = δ), kPoly w I γ := by
    intro δ
    unfold kPush
    simp_rw [finsum_eq_if]
    rw [finsum_eq_sum_of_support_subset _ (s := S), Finset.sum_filter]
    intro γ hγ
    apply hS
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hγ ⊢
    exact hγ.2
  unfold kSumAt
  rw [finsum_eq_sum_of_support_subset _ (s := S) (fun γ hγ => hS fun h => hγ (by simp [h])),
    finsum_eq_sum_of_support_subset _ (s := S.image ρ)]
  · simp_rw [hK, Int.cast_sum, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := ρ) (t := S.image ρ)
      (fun γ hγ => Finset.mem_image_of_mem ρ hγ)]
    refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ hγ => ?_
    rw [(Finset.mem_filter.mp hγ).2]
  · intro δ hδ
    rw [Function.mem_support, hK] at hδ
    have h1 : (∑ γ ∈ S.filter (fun γ => ρ γ = δ), kPoly w I γ) ≠ 0 := by
      intro h; apply hδ; rw [h]; simp
    obtain ⟨γ, hγ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    rw [Finset.mem_filter] at hγ
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨γ, hγ.1, hγ.2⟩)

/-- The generating function of a convolution is the product of the generating functions. -/
theorem finsum_conv (Kp Km : Wt n → ℤ) (hp : (Function.support Kp).Finite)
    (hm : (Function.support Km).Finite) :
    ∑ᶠ δ, ((∑ᶠ α, Kp α * Km (δ - α) : ℤ) : SymFrac n) * expW δ =
      (∑ᶠ α, (Kp α : SymFrac n) * expW α) * ∑ᶠ β, (Km β : SymFrac n) * expW β := by
  classical
  set Sp := hp.toFinset
  have hSp : Function.support Kp ⊆ Sp := by simp [Sp]
  have hm' : ∀ α, (Function.support fun δ => (Km (δ - α) : SymFrac n) * expW δ).Finite := by
    intro α
    refine (hm.image (· + α)).subset fun δ hδ => ⟨δ - α, ?_, by simp⟩
    intro h; apply hδ; simp [h]
  have hmE : (Function.support fun β => (Km β : SymFrac n) * expW β).Finite :=
    hm.subset fun β hβ h => hβ (by simp [h])
  have hconv : ∀ δ, ∑ᶠ α, Kp α * Km (δ - α) = ∑ α ∈ Sp, Kp α * Km (δ - α) :=
    fun δ => finsum_eq_sum_of_support_subset _ fun α hα => hSp fun h => hα (by simp [h])
  simp_rw [hconv, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [finsum_sum_comm _ _ (fun α _ => by
    refine (hm' α).subset fun δ hδ h => hδ ?_
    simp only at h ⊢
    rw [mul_assoc, h, mul_zero])]
  rw [finsum_eq_sum_of_support_subset (fun α => (Kp α : SymFrac n) * expW α)
    (s := Sp) (fun α hα => hSp fun h => hα (by simp [h])), Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp_rw [mul_assoc]
  rw [← mul_finsum' _ _ (hm' α)]
  congr 1
  rw [mul_finsum' _ _ hmE, ← finsum_comp_equiv (Equiv.addRight α)]
  refine finsum_congr fun β => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, expW_add]
  ring

/-- `Σ_δ (coefficients of ∏_{i ∈ s} (1 - e^{v i}))(δ) e^δ = ∏_{i ∈ s} (1 - e^{v i})`. -/
theorem finsum_oneSubProdF {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → Wt n) :
    ∑ᶠ δ, (oneSubProdF s v δ : SymFrac n) * expW δ = ∏ i ∈ s, (1 - expW (v i)) := by
  classical
  set f : Wt n → ℤ := fun γ => if γ = 0 then 1 else 0
  have hf : (Function.support f).Finite :=
    (Set.finite_singleton 0).subset fun γ hγ => by
      by_contra h; exact hγ (by simp [f, show γ ≠ 0 from h])
  have heq : oneSubProdF s v = altSum v s f := by
    funext δ
    unfold oneSubProdF altSum
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [f, sub_eq_zero, eq_comm]
  rw [heq, (finsum_altSum v s f hf).2]
  rw [finsum_eq_single _ 0 (fun γ hγ => by simp [f, hγ])]
  simp [f, expW_zero]

end Sums

section Product

variable {σ : Type*} (pos : σ → Bool) (freeB : MinusC pos → Bool)

/-- The substitution killing the negative coordinates that are not free. -/
def killMap :
    MvPolynomial (MinusC pos) ℂ →ₐ[ℂ] MvPolynomial {x : MinusC pos // freeB x = true} ℂ :=
  aeval fun x => if h : freeB x = true then X ⟨x, h⟩ else 0

/-- The product of `Z ⊆ 𝕍⁺` with the linear subspace of `𝕍⁻` cut out by the negative
coordinates that are not free. -/
def prodSet (Z : Set (PlusC pos → ℂ)) : Set (σ → ℂ) :=
  {y | (∀ x : MinusC pos, freeB x = false → y x.1 = 0) ∧ (fun x : PlusC pos => y x.1) ∈ Z}

/-- `σ ≃ 𝕍⁻-coordinates ⊕ 𝕍⁺-coordinates`. -/
def splitEqv : σ ≃ MinusC pos ⊕ PlusC pos where
  toFun x := if h : pos x = false then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, by simpa using h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv x := by
    by_cases h : pos x = false <;> simp [h]
  right_inv y := by
    rcases y with ⟨x, h⟩ | ⟨x, h⟩
    · simp [h]
    · simp [h]

/-- `ℂ[σ] ≃ ℂ[𝕍⁺][𝕍⁻]`. -/
def splitAlg :
    MvPolynomial σ ℂ ≃ₐ[ℂ] MvPolynomial (MinusC pos) (MvPolynomial (PlusC pos) ℂ) :=
  (renameEquiv ℂ (splitEqv pos)).trans (sumAlgEquiv ℂ (MinusC pos) (PlusC pos))

theorem splitAlg_X_minus (x : σ) (h : pos x = false) : splitAlg pos (X x) = X ⟨x, h⟩ := by
  simp [splitAlg, splitEqv, h, sumToIter_Xl]

theorem splitAlg_X_plus (x : σ) (h : pos x = true) : splitAlg pos (X x) = C (X ⟨x, h⟩) := by
  have h' : ¬ pos x = false := by simp [h]
  simp [splitAlg, splitEqv, h', sumToIter_Xr]

theorem splitAlg_C (c : ℂ) :
    splitAlg pos (C c : MvPolynomial σ ℂ) = C (C c) := by
  rw [show (C c : MvPolynomial σ ℂ) = algebraMap ℂ _ c from rfl, AlgEquiv.commutes]
  rfl

theorem splitAlg_symm_C (p : MvPolynomial (PlusC pos) ℂ) :
    (splitAlg pos).symm (C p) = rename Subtype.val p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [rename_C, AlgEquiv.symm_apply_eq, splitAlg_C]
  | add p q hp hq => rw [C_add, map_add, hp, hq, map_add]
  | mul_X p z hp =>
    rw [C_mul, _root_.map_mul, hp, _root_.map_mul, rename_X]
    congr 1
    rw [AlgEquiv.symm_apply_eq, splitAlg_X_plus pos z.1 z.2]

/-- Evaluation at the point with `𝕍⁺`-part `z` and `𝕍⁻`-part `u`. -/
theorem eval_splitAlg (z : PlusC pos → ℂ) (u : MinusC pos → ℂ) (f : MvPolynomial σ ℂ) :
    eval (fun x => if h : pos x = false then u ⟨x, h⟩ else z ⟨x, by simpa using h⟩) f =
      eval u (map (eval z) (splitAlg pos f)) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [splitAlg_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p x hp =>
    simp only [_root_.map_mul, hp, eval_X]
    congr 1
    by_cases hx : pos x = false
    · rw [splitAlg_X_minus pos x hx]; simp [hx]
    · have hx' : pos x = true := by simpa using hx
      rw [splitAlg_X_plus pos x hx']; simp [hx]

/-- A polynomial vanishing on `Z × 𝕍⁻` lies in the ideal generated by the vanishing ideal of
`Z`. -/
theorem mem_map_inclPlus (Z : Set (PlusC pos → ℂ)) (h : MvPolynomial σ ℂ)
    (hh : ∀ y : σ → ℂ, (fun x : PlusC pos => y x.1) ∈ Z → eval y h = 0) :
    h ∈ (vanishingIdeal ℂ Z).map (inclPlus pos) := by
  have hcoeff : ∀ d, coeff d (splitAlg pos h) ∈ vanishingIdeal ℂ Z := by
    intro d
    rw [mem_vanishingIdeal_iff]
    intro z hz
    have h0 : map (eval z) (splitAlg pos h) = 0 := by
      apply MvPolynomial.funext
      intro u
      rw [← eval_splitAlg, map_zero]
      apply hh
      convert hz using 1
      funext x
      simp [x.2]
    rw [aeval_eq_eval, ← coeff_map, h0, coeff_zero]
  have hC : splitAlg pos h ∈ (vanishingIdeal ℂ Z).map C := mem_map_C_iff.mpr hcoeff
  rw [← (splitAlg pos).symm_apply_apply h]
  have hle : ((vanishingIdeal ℂ Z).map (C : MvPolynomial (PlusC pos) ℂ →+* _)).map
      (splitAlg pos).symm ≤ (vanishingIdeal ℂ Z).map (inclPlus pos) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro p hp
    simp only [Ideal.mem_comap, RingHom.coe_coe]
    rw [splitAlg_symm_C]
    exact Ideal.mem_map_of_mem _ hp
  exact hle (Ideal.mem_map_of_mem _ hC)

/-- **The vanishing ideal of a product.** The vanishing ideal of `Z × L`, where `Z ⊆ 𝕍⁺` and
`L ⊆ 𝕍⁻` is the subspace cut out by the negative coordinates that are not free, is `extSum` of the
vanishing ideal of `Z` and the kernel of `killMap`. -/
theorem vanishingIdeal_prodSet (Z : Set (PlusC pos → ℂ)) :
    vanishingIdeal ℂ (prodSet pos freeB Z) =
      extSum pos (vanishingIdeal ℂ Z) (RingHom.ker (killMap pos freeB)) := by
  apply le_antisymm
  · intro g hg
    rw [mem_vanishingIdeal_iff] at hg
    -- kill the eliminated coordinates
    set kap : σ → MvPolynomial σ ℂ := fun x =>
      if h : pos x = false then (if freeB ⟨x, h⟩ = true then X x else 0) else X x
    set Q2 : Ideal (MvPolynomial σ ℂ) := (RingHom.ker (killMap pos freeB)).map (inclMinus pos)
    have hX : ∀ x (h : pos x = false), freeB ⟨x, h⟩ = false → X x ∈ Q2 := by
      intro x h hf
      have : X (⟨x, h⟩ : MinusC pos) ∈ RingHom.ker (killMap pos freeB) := by
        rw [RingHom.mem_ker]; simp [killMap, hf]
      have := Ideal.mem_map_of_mem (inclMinus pos) this
      simpa [inclMinus, Q2] using this
    have hdiff : g - aeval kap g ∈ Q2 := by
      have hq : (Ideal.Quotient.mkₐ ℂ Q2).comp (aeval kap) = Ideal.Quotient.mkₐ ℂ Q2 := by
        apply MvPolynomial.algHom_ext
        intro x
        simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, kap]
        by_cases h : pos x = false
        · by_cases hf : freeB ⟨x, h⟩ = true
          · simp [h, hf]
          · have hf' : freeB ⟨x, h⟩ = false := by simpa using hf
            simp only [h, hf, dif_pos, if_false, map_zero]
            exact ((Ideal.Quotient.mkₐ_eq_mk ℂ Q2) ▸
              (Ideal.Quotient.eq_zero_iff_mem.mpr (hX x h hf'))).symm
        · simp [h]
      have h1 := AlgHom.congr_fun hq g
      simp only [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h1
      exact Ideal.Quotient.eq.mp h1.symm
    have hkap : aeval kap g ∈ (vanishingIdeal ℂ Z).map (inclPlus pos) := by
      apply mem_map_inclPlus
      intro y hy
      rw [eval_aeval]
      apply hg
      refine ⟨fun x hx => ?_, ?_⟩
      · simp [kap, x.2, hx]
      · convert hy using 1
        funext x
        simp [kap, x.2]
    have : g = (g - aeval kap g) + aeval kap g := by ring
    rw [this, extSum]
    exact Ideal.add_mem _ (Ideal.mem_sup_right hdiff) (Ideal.mem_sup_left hkap)
  · rw [extSum, sup_le_iff]
    constructor
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
      intro y hy
      rw [inclPlus, aeval_eq_eval, eval_rename]
      exact (mem_vanishingIdeal_iff.mp hf) _ hy.2
    · rw [Ideal.map_le_iff_le_comap]
      intro q hq
      rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
      intro y hy
      rw [inclMinus, aeval_eq_eval, eval_rename]
      have : (eval (y ∘ Subtype.val) : MvPolynomial (MinusC pos) ℂ →+* ℂ) =
          (eval fun x : {x : MinusC pos // freeB x = true} => y x.1.1).comp
            (killMap pos freeB : _ →+* _) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [killMap]
        · intro x
          by_cases hx : freeB x = true
          · simp [killMap, hx]
          · have hx' : freeB x = false := by simpa using hx
            simp [killMap, hx, hy.1 x hx']
      rw [this, RingHom.comp_apply, RingHom.coe_coe, RingHom.mem_ker.mp hq, map_zero]

end Product

section Mat

variable {m : ℕ} (a c : Fin (m + 1)) {R : Type*} [CommRing R]

/-- The column `a` of `B` without its entry in row `c`. -/
def lv (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Fin (m + 1) → R :=
  fun j => if j = c then 0 else B j a

/-- The row `c` of `B` without its entry in column `a`. -/
def rv (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Fin (m + 1) → R :=
  fun i => if i = a then 0 else B c i

/-- `L = 1 + l e_cᵀ`. -/
def Lm (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  1 + vecMulVec (lv a c B) (Pi.single c 1)

/-- `R = 1 + e_a rᵀ`. -/
def Rm (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  1 + vecMulVec (Pi.single a 1) (rv a c B)

/-- `L⁻¹ = 1 - l e_cᵀ`. -/
def Lmi (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  1 - vecMulVec (lv a c B) (Pi.single c 1)

/-- `R⁻¹ = 1 - e_a rᵀ`. -/
def Rmi (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  1 - vecMulVec (Pi.single a 1) (rv a c B)

/-- `B̃ = B″ - v uᵀ` off the cross of `(c, a)`, and `B` on it. -/
def newB (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun j i => if j = c ∨ i = a then B j i else B j i - B j a * B c i

/-- The inverse of `newB`. -/
def oldB (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun j i => if j = c ∨ i = a then B j i else B j i + B j a * B c i

/-- `A′ = R A L`. -/
def newA (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Rm a c B * A * Lm a c B

/-- The inverse of `newA`. -/
def oldA (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Rmi a c B * A * Lmi a c B

/-- `D = 1 ⊕ B̃`: the entry `1` at `(c, a)`, zero on the rest of the cross. -/
def Dm (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun j i => if j = c ∨ i = a then (if j = c ∧ i = a then 1 else 0)
    else B j i - B j a * B c i

variable {a c}

theorem lv_newB (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : lv a c (newB a c B) = lv a c B := by
  funext j; simp [lv, newB]

theorem rv_newB (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : rv a c (newB a c B) = rv a c B := by
  funext i; simp [rv, newB]

theorem lv_oldB (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : lv a c (oldB a c B) = lv a c B := by
  funext j; simp [lv, oldB]

theorem rv_oldB (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : rv a c (oldB a c B) = rv a c B := by
  funext i; simp [rv, oldB]

theorem newB_oldB (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : newB a c (oldB a c B) = B := by
  ext j i
  simp only [newB, oldB, of_apply]
  by_cases h : j = c ∨ i = a
  · simp [h]
  · simp only [h, if_false, true_or, or_true, if_true]
    ring

theorem oldB_newB (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : oldB a c (newB a c B) = B := by
  ext j i
  simp only [newB, oldB, of_apply]
  by_cases h : j = c ∨ i = a
  · simp [h]
  · simp only [h, if_false, true_or, or_true, if_true]
    ring

theorem vecMulVec_mul_vecMulVec' (u v u' v' : Fin (m + 1) → R) :
    vecMulVec u v * vecMulVec u' v' = (v ⬝ᵥ u') • vecMulVec u v' := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem lv_self (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : lv a c B c = 0 := by simp [lv]

theorem rv_self (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : rv a c B a = 0 := by simp [rv]

theorem Lm_mul_Lmi (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Lm a c B * Lmi a c B = 1 := by
  rw [Lm, Lmi, add_mul, one_mul, mul_sub, mul_one, vecMulVec_mul_vecMulVec', single_dotProduct,
    lv_self, mul_zero, zero_smul, sub_zero]
  abel

theorem Lmi_mul_Lm (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Lmi a c B * Lm a c B = 1 := by
  rw [Lm, Lmi, sub_mul, one_mul, mul_add, mul_one, vecMulVec_mul_vecMulVec', single_dotProduct,
    lv_self, mul_zero, zero_smul, add_zero]
  abel

theorem Rm_mul_Rmi (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Rm a c B * Rmi a c B = 1 := by
  rw [Rm, Rmi, add_mul, one_mul, mul_sub, mul_one, vecMulVec_mul_vecMulVec', dotProduct_single,
    rv_self, zero_mul, zero_smul, sub_zero]
  abel

theorem Rmi_mul_Rm (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Rmi a c B * Rm a c B = 1 := by
  rw [Rm, Rmi, sub_mul, one_mul, mul_add, mul_one, vecMulVec_mul_vecMulVec', dotProduct_single,
    rv_self, zero_mul, zero_smul, add_zero]
  abel

theorem det_Lm (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : (Lm a c B).det = 1 := by
  rw [Lm, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, single_dotProduct,
    lv_self, mul_zero, add_zero]

theorem det_Rm (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : (Rm a c B).det = 1 := by
  rw [Rm, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_single,
    rv_self, zero_mul, add_zero]

theorem newA_oldA (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    newA a c (oldA a c A B) (oldB a c B) = A := by
  simp only [newA, oldA, Rm, Lm, rv_oldB, lv_oldB]
  rw [← Rm, ← Lm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Rm_mul_Rmi, Matrix.one_mul,
    Matrix.mul_assoc, Lmi_mul_Lm, Matrix.mul_one]

theorem oldA_newA (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    oldA a c (newA a c A B) (newB a c B) = A := by
  simp only [newA, oldA, Rmi, Lmi, rv_newB, lv_newB]
  rw [← Rmi, ← Lmi, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Rmi_mul_Rm, Matrix.one_mul,
    Matrix.mul_assoc, Lm_mul_Lmi, Matrix.mul_one]

variable {S : Type*} [CommRing S] (f : R →+* S)

theorem map_lv (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (fun j => f (lv a c B j)) = lv a c (f.mapMatrix B) := by
  funext j; simp only [lv]; split_ifs <;> simp

theorem map_rv (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (fun j => f (rv a c B j)) = rv a c (f.mapMatrix B) := by
  funext j; simp only [rv]; split_ifs <;> simp

theorem mapMatrix_vecMulVec (u v : Fin (m + 1) → R) :
    f.mapMatrix (vecMulVec u v) = vecMulVec (fun j => f (u j)) (fun j => f (v j)) := by
  ext i j; simp [vecMulVec_apply]

theorem map_single_one :
    (fun j => f ((Pi.single c (1 : R) : Fin (m + 1) → R) j)) = Pi.single c 1 := by
  funext j; by_cases h : j = c
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem map_Lm (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    f.mapMatrix (Lm a c B) = Lm a c (f.mapMatrix B) := by
  rw [Lm, Lm, map_add, _root_.map_one, mapMatrix_vecMulVec, map_lv, map_single_one]

theorem map_Rm (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    f.mapMatrix (Rm a c B) = Rm a c (f.mapMatrix B) := by
  rw [Rm, Rm, map_add, _root_.map_one, mapMatrix_vecMulVec, map_rv, map_single_one]

theorem map_Lmi (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    f.mapMatrix (Lmi a c B) = Lmi a c (f.mapMatrix B) := by
  rw [Lmi, Lmi, map_sub, _root_.map_one, mapMatrix_vecMulVec, map_lv, map_single_one]

theorem map_Rmi (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    f.mapMatrix (Rmi a c B) = Rmi a c (f.mapMatrix B) := by
  rw [Rmi, Rmi, map_sub, _root_.map_one, mapMatrix_vecMulVec, map_rv, map_single_one]

theorem map_newA (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    f.mapMatrix (newA a c A B) = newA a c (f.mapMatrix A) (f.mapMatrix B) := by
  rw [newA, newA, _root_.map_mul, _root_.map_mul, map_Rm, map_Lm]

theorem map_oldA (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    f.mapMatrix (oldA a c A B) = oldA a c (f.mapMatrix A) (f.mapMatrix B) := by
  rw [oldA, oldA, _root_.map_mul, _root_.map_mul, map_Rmi, map_Lmi]

theorem map_newB (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    f.mapMatrix (newB a c B) = newB a c (f.mapMatrix B) := by
  ext j i; simp only [newB, RingHom.mapMatrix_apply, map_apply, of_apply]
  split_ifs <;> simp

theorem map_oldB (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    f.mapMatrix (oldB a c B) = oldB a c (f.mapMatrix B) := by
  ext j i; simp only [oldB, RingHom.mapMatrix_apply, map_apply, of_apply]
  split_ifs <;> simp

theorem Dm_row (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (fun i => Dm a c B c i) = Pi.single a 1 := by
  funext i; by_cases h : i = a
  · subst h; simp [Dm]
  · simp [Dm, h, Pi.single_apply]

theorem Dm_col (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (fun j => Dm a c B j a) = Pi.single c 1 := by
  funext j; by_cases h : j = c
  · subst h; simp [Dm]
  · simp [Dm, h, Pi.single_apply]

/-- `B = L (1 ⊕ B̃) R` when `B_ca = 1`. -/
theorem Lm_Dm_Rm (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hB : B c a = 1) :
    Lm a c B * Dm a c B * Rm a c B = B := by
  have h1 : Lm a c B * Dm a c B = Dm a c B + vecMulVec (lv a c B) (Pi.single a 1) := by
    rw [Lm, add_mul, Matrix.one_mul, NParam.vecMulVec_mul', single_one_vecMul,
      show (Dm a c B).row c = Pi.single a 1 from Dm_row (a := a) (c := c) B]
  have h2 : (Dm a c B + vecMulVec (lv a c B) (Pi.single a 1)) *ᵥ Pi.single a 1 =
      Pi.single c 1 + lv a c B := by
    rw [mulVec_single_one]
    funext j
    simp only [Matrix.col_apply, Matrix.add_apply, vecMulVec_apply, mul_one, Pi.add_apply]
    have hc := congr_fun (Dm_col (a := a) (c := c) B) j
    rw [hc]
    simp
  rw [h1, Rm, Matrix.mul_add, Matrix.mul_one, NParam.mul_vecMulVec', h2]
  ext j i
  simp only [Matrix.add_apply, vecMulVec_apply, Pi.add_apply, Dm, of_apply, lv, rv,
    Pi.single_apply]
  by_cases hj : j = c <;> by_cases hi : i = a
  · subst hj hi; simp [hB]
  · subst hj; simp [hi]
  · subst hi; simp [hj]
  · simp [hj, hi]

end Mat

section Block

variable {m : ℕ} {a c : Fin (m + 1)} {R : Type*} [CommRing R]

theorem newB_submatrix (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (newB a c B).submatrix c.succAbove a.succAbove =
      (Dm a c B).submatrix c.succAbove a.succAbove := by
  ext j i; simp [newB, Dm, Fin.succAbove_ne]

theorem det_Dm (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (Dm a c B).det = (-1) ^ ((c : ℕ) + (a : ℕ)) *
      ((Dm a c B).submatrix c.succAbove a.succAbove).det := by
  rw [det_succ_row _ c, Finset.sum_eq_single a]
  · simp [Dm]
  · intro j _ hj; simp [Dm, hj]
  · simp

theorem mul_Dm_apply_a (A' B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin (m + 1)) :
    (A' * Dm a c B) i a = A' i c := by
  rw [mul_apply, Finset.sum_eq_single c]
  · simp [Dm]
  · intro l _ hl; simp [Dm, hl]
  · simp

theorem mul_Dm_apply_succAbove (A' B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin (m + 1))
    (k : Fin m) : (A' * Dm a c B) i (a.succAbove k) =
      ∑ l, A' i (c.succAbove l) * (Dm a c B).submatrix c.succAbove a.succAbove l k := by
  rw [mul_apply, Fin.sum_univ_succAbove _ c]
  simp [Dm, Fin.succAbove_ne]

theorem Dm_mul_apply_c (A' B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (j : Fin (m + 1)) :
    (Dm a c B * A') c j = A' a j := by
  rw [mul_apply, Finset.sum_eq_single a]
  · simp [Dm]
  · intro l _ hl; simp [Dm, hl]
  · simp

theorem Dm_mul_apply_succAbove (A' B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (k : Fin m)
    (j : Fin (m + 1)) : (Dm a c B * A') (c.succAbove k) j =
      ∑ l, (Dm a c B).submatrix c.succAbove a.succAbove k l * A' (a.succAbove l) j := by
  rw [mul_apply, Fin.sum_univ_succAbove _ a]
  simp [Dm, Fin.succAbove_ne]

/-- `A′ (1 ⊕ B̃) = 0 = (1 ⊕ B̃) A′` if and only if row `a` and column `c` of `A′` vanish
and `Ã B̃ = 0 = B̃ Ã`. -/
theorem mul_Dm_eq_zero_iff (A' B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (A' * Dm a c B = 0 ∧ Dm a c B * A' = 0) ↔
      ((∀ j, A' a j = 0) ∧ (∀ i, A' i c = 0) ∧
        A'.submatrix a.succAbove c.succAbove * (Dm a c B).submatrix c.succAbove a.succAbove = 0 ∧
        (Dm a c B).submatrix c.succAbove a.succAbove *
          A'.submatrix a.succAbove c.succAbove = 0) := by
  set Bt := (Dm a c B).submatrix c.succAbove a.succAbove
  have h1 : A' * Dm a c B = 0 ↔ (∀ i, A' i c = 0) ∧
      ∀ i k, ∑ l, A' i (c.succAbove l) * Bt l k = 0 := by
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i k => ?_⟩
      · rw [← mul_Dm_apply_a (a := a) (c := c) A' B i, h, Matrix.zero_apply]
      · rw [← mul_Dm_apply_succAbove (a := a) (c := c) A' B i k, h, Matrix.zero_apply]
    · rintro ⟨hc, hk⟩
      ext i k
      rw [Matrix.zero_apply]
      refine Fin.succAboveCases a ?_ (fun k => ?_) k
      · rw [mul_Dm_apply_a, hc]
      · rw [mul_Dm_apply_succAbove, hk]
  have h2 : Dm a c B * A' = 0 ↔ (∀ j, A' a j = 0) ∧
      ∀ k j, ∑ l, Bt k l * A' (a.succAbove l) j = 0 := by
    constructor
    · intro h
      refine ⟨fun j => ?_, fun k j => ?_⟩
      · rw [← Dm_mul_apply_c (a := a) (c := c) A' B j, h, Matrix.zero_apply]
      · rw [← Dm_mul_apply_succAbove (a := a) (c := c) A' B k j, h, Matrix.zero_apply]
    · rintro ⟨hc, hk⟩
      ext k j
      rw [Matrix.zero_apply]
      refine Fin.succAboveCases c ?_ (fun k => ?_) k
      · rw [Dm_mul_apply_c, hc]
      · rw [Dm_mul_apply_succAbove, hk]
  rw [h1, h2]
  constructor
  · rintro ⟨⟨hc, hk⟩, ⟨ha, hk'⟩⟩
    refine ⟨ha, hc, ?_, ?_⟩
    · ext i k; rw [Matrix.zero_apply, mul_apply]; exact hk _ k
    · ext k j; rw [Matrix.zero_apply, mul_apply]; exact hk' k _
  · rintro ⟨ha, hc, hAB, hBA⟩
    refine ⟨⟨hc, fun i k => ?_⟩, ⟨ha, fun k j => ?_⟩⟩
    · refine Fin.succAboveCases a ?_ (fun i => ?_) i
      · simp [ha]
      · have := congr_fun (congr_fun hAB i) k
        rwa [mul_apply] at this
    · refine Fin.succAboveCases c ?_ (fun j => ?_) j
      · simp [hc]
      · have := congr_fun (congr_fun hBA k) j
        rwa [mul_apply] at this

/-- The adjugate of `1 ⊕ B̃` at `(a, c)`. -/
theorem adjugate_Dm_ac (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (Dm a c B).adjugate a c = (-1) ^ ((c : ℕ) + (a : ℕ)) *
      ((Dm a c B).submatrix c.succAbove a.succAbove).det := by
  rw [adjugate_apply, ← det_Dm]
  congr 1
  rw [← Dm_row (a := a) (c := c) B]
  exact updateRow_eq_self _ _

theorem adjugate_Dm_ic (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin (m + 1)) (hi : i ≠ a) :
    (Dm a c B).adjugate i c = 0 := by
  rw [adjugate_apply]
  apply det_eq_zero_of_column_eq_zero a
  intro k
  by_cases hk : k = c
  · subst hk; simp [Pi.single_apply, hi.symm]
  · rw [updateRow_ne hk]; simp [Dm, hk]

theorem adjugate_Dm_aj (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (j : Fin (m + 1)) (hj : j ≠ c) :
    (Dm a c B).adjugate a j = 0 := by
  rw [adjugate_apply]
  apply det_zero_of_row_eq hj
  rw [updateRow_self, updateRow_ne (Ne.symm hj), ← Dm_row (a := a) (c := c) B]

theorem adjugate_Dm_succAbove (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i j : Fin m) :
    (Dm a c B).adjugate (a.succAbove i) (c.succAbove j) = (-1) ^ ((c : ℕ) + (a : ℕ)) *
      ((Dm a c B).submatrix c.succAbove a.succAbove).adjugate i j := by
  rw [adjugate_apply, adjugate_apply, det_succ_row _ c, Finset.sum_eq_single a]
  · rw [updateRow_ne (Fin.succAbove_ne c j).symm]
    simp only [Dm, of_apply, true_or, and_self, if_true, mul_one]
    congr 2
    ext k l
    simp only [submatrix_apply, updateRow_apply, Fin.succAbove_right_inj, of_apply, Dm,
      Fin.succAbove_ne, or_self, if_false, Pi.single_apply]
  · intro k _ hk
    rw [updateRow_ne (Fin.succAbove_ne c j).symm]
    simp [Dm, hk]
  · simp

end Block

section Points

variable {m : ℕ} {a c : Fin (m + 1)}

theorem rank_le_one_iff_cross (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hrow : ∀ j, M a j = 0) (hcol : ∀ i, M i c = 0) :
    M.rank ≤ 1 ↔ (M.submatrix a.succAbove c.succAbove).rank ≤ 1 := by
  constructor
  · intro h
    obtain ⟨u, v, huv⟩ := NParam.exists_vecMulVec_of_rank_le_one M h
    have : M.submatrix a.succAbove c.succAbove =
        vecMulVec (fun i => u (a.succAbove i)) (fun j => v (c.succAbove j)) := by
      rw [huv]; ext; simp [vecMulVec_apply]
    rw [this]; exact NParam.rank_vecMulVec_le _ _
  · intro h
    obtain ⟨u, v, huv⟩ := NParam.exists_vecMulVec_of_rank_le_one _ h
    have : M = vecMulVec (Fin.insertNth a 0 u) (Fin.insertNth c 0 v) := by
      ext i j
      refine Fin.succAboveCases a ?_ (fun i => ?_) i
      · simp [hrow, vecMulVec_apply]
      · refine Fin.succAboveCases c ?_ (fun j => ?_) j
        · simp [hcol, vecMulVec_apply]
        · have := congr_fun (congr_fun huv i) j
          simpa [vecMulVec_apply] using this
    rw [this]; exact NParam.rank_vecMulVec_le _ _

theorem neg_one_pow_ne_zero' (k : ℕ) : ((-1 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)

/-- `(-1)^k (-1)^k = 1` in `ℂ`, for every natural number `k`. -/
theorem neg_one_pow_mul_self (k : ℕ) : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by
  rw [← mul_pow]; norm_num

theorem rank_newA (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    (newA a c A B).rank = A.rank := by
  rw [newA, rank_mul_eq_left_of_isUnit_det _ _ (by rw [det_Lm]; exact isUnit_one),
    rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_Rm]; exact isUnit_one)]

theorem det_eq_det_Dm (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hB : B c a = 1) :
    B.det = (Dm a c B).det := by
  have h := congrArg Matrix.det (Lm_Dm_Rm B hB)
  rw [det_mul, det_mul, det_Lm, det_Rm, one_mul, mul_one] at h
  exact h.symm

theorem mul_left_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A B L D R Ri : Matrix n n ℂ} (hB : L * D * R = B) (hRRi : R * Ri = 1) (hRiR : Ri * R = 1) :
    A * B = 0 ↔ R * A * L * D = 0 := by
  constructor
  · intro h
    have : A * L * D = 0 := by
      have h' : A * L * D * (R * Ri) = A * B * Ri := by
        rw [← hB]; simp only [Matrix.mul_assoc]
      rwa [hRRi, Matrix.mul_one, h, Matrix.zero_mul] at h'
    simp only [Matrix.mul_assoc] at this ⊢
    rw [this, Matrix.mul_zero]
  · intro h
    have : A * B = Ri * (R * A * L * D) * R := by
      rw [← hB]; simp only [← Matrix.mul_assoc]; rw [hRiR, Matrix.one_mul]
    rw [this, h, Matrix.mul_zero, Matrix.zero_mul]

/-- For square complex matrices with `B = L D R` and `Li` a two-sided inverse of `L`: `B A = 0` if
and only if `D (R A L) = 0`. -/
theorem mul_right_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A B L D R Li : Matrix n n ℂ} (hB : L * D * R = B) (hLLi : L * Li = 1) (hLiL : Li * L = 1) :
    B * A = 0 ↔ D * (R * A * L) = 0 := by
  constructor
  · intro h
    have : D * (R * A * L) = Li * (B * A) * L := by
      rw [← hB]; simp only [← Matrix.mul_assoc]; rw [hLiL, Matrix.one_mul]
    rw [this, h, Matrix.mul_zero, Matrix.zero_mul]
  · intro h
    have : B * A = L * (D * (R * A * L)) * Li := by
      rw [← hB]; simp only [Matrix.mul_assoc]; rw [hLLi, Matrix.mul_one]
    rw [this, h, Matrix.mul_zero, Matrix.zero_mul]

theorem mul_eq_zero_iff_newA (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hB : B c a = 1) :
    A * B = 0 ↔ newA a c A B * Dm a c B = 0 :=
  mul_left_eq_zero_iff (Lm_Dm_Rm B hB) (Rm_mul_Rmi B) (Rmi_mul_Rm B)

theorem mul_eq_zero_iff_newA' (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hB : B c a = 1) :
    B * A = 0 ↔ Dm a c B * newA a c A B = 0 :=
  mul_right_eq_zero_iff (Lm_Dm_Rm B hB) (Lm_mul_Lmi B) (Lmi_mul_Lm B)

theorem smul_mul_eq_zero_iff {s x : ℂ} (hs : s ≠ 0) : s * x = 0 ↔ x = 0 :=
  mul_eq_zero.trans (or_iff_right hs)

/-- **Lemma 12.2 for `𝒩`, on points.** For `B_ca = 1`, `(A, B) ∈ 𝒩_n` if and only if row `a`
and column `c` of `A′` vanish and `(Ã, B̃) ∈ 𝒩_{n-1}`. -/
theorem N_iff (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hB : B c a = 1) :
    (A.rank ≤ 1 ∧ A * B = 0 ∧ B * A = 0 ∧ B.det = 0) ↔
      ((∀ j, newA a c A B a j = 0) ∧ (∀ i, newA a c A B i c = 0) ∧
        ((newA a c A B).submatrix a.succAbove c.succAbove).rank ≤ 1 ∧
        (newA a c A B).submatrix a.succAbove c.succAbove *
          (Dm a c B).submatrix c.succAbove a.succAbove = 0 ∧
        (Dm a c B).submatrix c.succAbove a.succAbove *
          (newA a c A B).submatrix a.succAbove c.succAbove = 0 ∧
        ((Dm a c B).submatrix c.succAbove a.succAbove).det = 0) := by
  rw [← rank_newA (a := a) (c := c) A B, mul_eq_zero_iff_newA A B hB,
    mul_eq_zero_iff_newA' A B hB, det_eq_det_Dm B hB, det_Dm,
    smul_mul_eq_zero_iff (neg_one_pow_ne_zero' _)]
  constructor
  · rintro ⟨hr, hAD, hDA, hd⟩
    obtain ⟨ha, hc, h1, h2⟩ := (mul_Dm_eq_zero_iff _ B).mp ⟨hAD, hDA⟩
    exact ⟨ha, hc, (rank_le_one_iff_cross _ ha hc).mp hr, h1, h2, hd⟩
  · rintro ⟨ha, hc, hr, h1, h2, hd⟩
    obtain ⟨hAD, hDA⟩ := (mul_Dm_eq_zero_iff _ B).mpr ⟨ha, hc, h1, h2⟩
    exact ⟨(rank_le_one_iff_cross _ ha hc).mpr hr, hAD, hDA, hd⟩

theorem conj_adjugate {n : Type*} [Fintype n] [DecidableEq n] {B L D R : Matrix n n ℂ}
    (hB : L * D * R = B) (hL : L.det = 1) (hR : R.det = 1) :
    R * B.adjugate * L = D.adjugate := by
  rw [← hB, adjugate_mul_distrib, adjugate_mul_distrib]
  have h1 : R * R.adjugate = 1 := by rw [mul_adjugate, hR, one_smul]
  have h2 : L.adjugate * L = 1 := by rw [adjugate_mul, hL, one_smul]
  calc R * (R.adjugate * (D.adjugate * L.adjugate)) * L
      = (R * R.adjugate) * D.adjugate * (L.adjugate * L) := by simp only [Matrix.mul_assoc]
    _ = D.adjugate := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

theorem smul_eq_adjugate_iff (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (bp : ℂ)
    (hB : B c a = 1) : bp • A = B.adjugate ↔ bp • newA a c A B = (Dm a c B).adjugate := by
  rw [← conj_adjugate (Lm_Dm_Rm B hB) (det_Lm B) (det_Rm B)]
  constructor
  · intro h; rw [← h, newA, Matrix.mul_smul, Matrix.smul_mul]
  · intro h
    have e1 : bp • A = Rmi a c B * (bp • newA a c A B) * Lmi a c B := by
      rw [newA, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simp only [← Matrix.mul_assoc]
      rw [Rmi_mul_Rm, Matrix.one_mul, Matrix.mul_assoc, Lm_mul_Lmi, Matrix.mul_one]
    rw [e1, h]
    simp only [← Matrix.mul_assoc]
    rw [Rmi_mul_Rm, Matrix.one_mul, Matrix.mul_assoc, Lm_mul_Lmi, Matrix.mul_one]

/-- **Lemma 12.2 for `𝒫`, on points.** For `B_ca = 1`, `det B = 0`, `bp ≠ 0` and `bp • A = adj(B)`
hold if and only if row `a` and column `c` of `A′ = newA a c A B` vanish, `det B̃ = 0`,
`(-1)^{c+a} bp ≠ 0` and `((-1)^{c+a} bp) • Ã = adj(B̃)`. Here `Ã` is `A′` without row `a` and
column `c`, and `B̃` is `Dm a c B` without row `c` and column `a`. -/
theorem P_iff (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (bp : ℂ) (hB : B c a = 1) :
    (B.det = 0 ∧ bp ≠ 0 ∧ bp • A = B.adjugate) ↔
      ((∀ j, newA a c A B a j = 0) ∧ (∀ i, newA a c A B i c = 0) ∧
        ((Dm a c B).submatrix c.succAbove a.succAbove).det = 0 ∧
        (-1) ^ ((c : ℕ) + (a : ℕ)) * bp ≠ 0 ∧
        ((-1) ^ ((c : ℕ) + (a : ℕ)) * bp) • (newA a c A B).submatrix a.succAbove c.succAbove =
          ((Dm a c B).submatrix c.succAbove a.succAbove).adjugate) := by
  have hdet : B.det = 0 ↔ ((Dm a c B).submatrix c.succAbove a.succAbove).det = 0 := by
    rw [det_eq_det_Dm B hB, det_Dm, smul_mul_eq_zero_iff (neg_one_pow_ne_zero' _)]
  rw [hdet, smul_eq_adjugate_iff A B bp hB]
  set s : ℂ := (-1) ^ ((c : ℕ) + (a : ℕ))
  set Bt := (Dm a c B).submatrix c.succAbove a.succAbove
  set A' := newA a c A B
  have hs : s ≠ 0 := neg_one_pow_ne_zero' _
  have hss : s * s = 1 := neg_one_pow_mul_self _
  constructor
  · rintro ⟨hd, hbp, h⟩
    have hent : ∀ i j, bp * A' i j = (Dm a c B).adjugate i j := fun i j => by
      have := congr_fun (congr_fun h i) j; simpa using this
    have ha : ∀ j, A' a j = 0 := by
      intro j
      by_cases hj : j = c
      · subst hj
        have := hent a j
        rw [adjugate_Dm_ac, hd, mul_zero] at this
        exact (mul_eq_zero.mp this).resolve_left hbp
      · have := hent a j
        rw [adjugate_Dm_aj B j hj] at this
        exact (mul_eq_zero.mp this).resolve_left hbp
    have hc : ∀ i, A' i c = 0 := by
      intro i
      by_cases hi : i = a
      · subst hi; exact ha c
      · have := hent i c
        rw [adjugate_Dm_ic B i hi] at this
        exact (mul_eq_zero.mp this).resolve_left hbp
    refine ⟨ha, hc, hd, mul_ne_zero hs hbp, ?_⟩
    ext i j
    have := hent (a.succAbove i) (c.succAbove j)
    rw [adjugate_Dm_succAbove] at this
    simp only [Matrix.smul_apply, submatrix_apply, smul_eq_mul]
    rw [mul_assoc, this, ← mul_assoc, hss, one_mul]
  · rintro ⟨ha, hc, hd, hbp, h⟩
    have hbp' : bp ≠ 0 := right_ne_zero_of_mul hbp
    refine ⟨hd, hbp', ?_⟩
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    refine Fin.succAboveCases a ?_ (fun i => ?_) i
    · by_cases hj : j = c
      · subst hj; rw [adjugate_Dm_ac, hd, mul_zero, ha, mul_zero]
      · rw [adjugate_Dm_aj B j hj, ha, mul_zero]
    · refine Fin.succAboveCases c ?_ (fun j => ?_) j
      · rw [adjugate_Dm_ic B _ (Fin.succAbove_ne a i), hc, mul_zero]
      · rw [adjugate_Dm_succAbove]
        have := congr_fun (congr_fun h i) j
        simp only [Matrix.smul_apply, submatrix_apply, smul_eq_mul] at this
        rw [← this, ← mul_assoc, ← mul_assoc, hss, one_mul]

end Points

section Hom

variable {τ τ' G : Type*} [AddCommMonoid G]

/-- A substitution by homogeneous polynomials of the degrees of the variables preserves
homogeneity. -/
theorem isWH_aeval (W : τ → G) (W' : τ' → G) (P : τ → MvPolynomial τ' ℂ)
    (hP : ∀ x, IsWeightedHomogeneous W' (P x) (W x)) {f : MvPolynomial τ ℂ} {γ : G}
    (hf : IsWeightedHomogeneous W f γ) : IsWeightedHomogeneous W' (aeval P f) γ := by
  classical
  rw [f.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  rw [aeval_monomial, ← hf (mem_support_iff.mp hd), Finsupp.weight_apply, ← zero_add (d.sum _)]
  refine (isWeightedHomogeneous_C W' _).mul ?_
  exact IsWeightedHomogeneous.prod _ _ _ fun x _ => (hP x).pow _

/-- Homogeneity of the entries of a matrix of polynomials, with the degrees `d i j`. -/
def HomMat {ι κ : Type*} (W : τ → G) (M : Matrix ι κ (MvPolynomial τ ℂ))
    (d : ι → κ → G) : Prop :=
  ∀ i j, IsWeightedHomogeneous W (M i j) (d i j)

/-- If the entries of `M` are homogeneous of degrees `dM i k`, those of `N` of degrees `dN k l`, and
`dM i k + dN k l = d i l` for all `i, k, l`, then the entries of `M N` are homogeneous of degrees
`d i l`. -/
theorem HomMat.mul {ι κ ν : Type*} [Fintype κ] {W : τ → G}
    {M : Matrix ι κ (MvPolynomial τ ℂ)} {N : Matrix κ ν (MvPolynomial τ ℂ)}
    {dM : ι → κ → G} {dN : κ → ν → G} {d : ι → ν → G}
    (hM : HomMat W M dM) (hN : HomMat W N dN) (hd : ∀ i k l, dM i k + dN k l = d i l) :
    HomMat W (M * N) d := fun i l => by
  rw [mul_apply]
  exact IsWeightedHomogeneous.sum _ _ _ fun k _ => hd i k l ▸ (hM i k).mul (hN k l)

end Hom

section HomGroup

variable {τ G : Type*}

/-- Homogeneity for an injective coarsening of the grading. -/
theorem isHomogeneous_comp_inj {G' : Type*} (f : (G →₀ ℤ) →+ (G' →₀ ℤ))
    (hf : Function.Injective f) (w : τ → G →₀ ℤ) (I : Ideal (MvPolynomial τ ℂ))
    (hI : IsHomogeneousIdeal w I) : IsHomogeneousIdeal (fun x => f (w x)) I := by
  classical
  intro p hp δ
  by_cases hδ : δ ∈ Set.range f
  · obtain ⟨γ, rfl⟩ := hδ
    have : weightedHomogeneousComponent (fun x => f (w x)) (f γ) p =
        weightedHomogeneousComponent w γ p := by
      rw [weightedHomogeneousComponent_apply, weightedHomogeneousComponent_apply]
      congr 1
      ext d
      simp only [Finset.mem_filter, weight_comp, hf.eq_iff]
    rw [this]; exact hI p hp γ
  · have : weightedHomogeneousComponent (fun x => f (w x)) δ p = 0 := by
      rw [weightedHomogeneousComponent_apply]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_filter, weight_comp] at hd
      exact absurd ⟨_, hd.2⟩ hδ
    rw [this]; exact I.zero_mem

end HomGroup

section Rho

variable {m : ℕ} (a c : Fin (m + 1))

/-- `ρ`, the projection killing `t_ac - β`. -/
abbrev rhoW : Wt (m + 1) →+ Wt (m + 1) := projW (tt a c - bet) (.col c)

theorem rho_apply (x : Wt (m + 1)) : rhoW a c x = x - x (.col c) • (tt a c - bet) := rfl

theorem rho_row (i : Fin (m + 1)) : rhoW a c (row i) = row i := by
  simp [rho_apply, row, Finsupp.single_apply]

theorem rho_bet : rhoW a c bet = bet := by
  simp [rho_apply, bet, Finsupp.single_apply]

theorem rho_col_ne (j : Fin (m + 1)) (hj : j ≠ c) : rhoW a c (col j) = col j := by
  simp [rho_apply, col, Finsupp.single_apply, hj]

theorem rho_kill : rhoW a c (bet - tt a c) = 0 := by
  rw [rho_apply]
  simp only [tt, row, col, bet, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
    Finsupp.single_apply]
  simp

theorem rho_mod (x y : Wt (m + 1)) (k : ℤ) (h : x = y + k • (bet - tt a c)) :
    rhoW a c x = rhoW a c y := by
  rw [h, map_add, map_zsmul, rho_kill, smul_zero, add_zero]

/-- The embedding `skipW a c : Wt m → Wt (m + 1)` sends `k` times the basis element `b` to `k` times
the basis element `skipBasis a c b`. -/
theorem skipW_single (b : GBasis m) (k : ℤ) :
    skipW a c (Finsupp.single b k) = Finsupp.single (skipBasis a c b) k := by
  simp [skipW, Finsupp.mapDomain_single]

theorem skipW_tt (i j : Fin m) : skipW a c (tt i j) = tt (a.succAbove i) (c.succAbove j) := by
  simp [tt, row, col, map_add, skipW_single, skipBasis]

theorem skipW_bet : skipW a c (bet : Wt m) = bet := by
  simp [bet, skipW_single, skipBasis]

theorem skipW_injective : Function.Injective (skipW a c) := by
  apply Finsupp.mapDomain_injective
  intro x y h
  cases x <;> cases y <;> simp [skipBasis] at h ⊢ <;>
    exact h

theorem rho_skipW (γ : Wt m) : rhoW a c (skipW a c γ) = skipW a c γ := by
  rw [rho_apply]
  have : (skipW a c γ) (.col c) = 0 := by
    apply Finsupp.mapDomain_notin_range
    rintro ⟨b, hb⟩
    cases b <;> simp [skipBasis] at hb
  rw [this, zero_smul, sub_zero]

/-- The positive grading of the slice at `B_ca`: `row_a ↦ 1`, `row_i ↦ 0`, `col_c ↦ 5`,
`col_j ↦ 2`, `β ↦ 6`. -/
def psiVal : GBasis (m + 1) → ℤ
  | .row i => if i = a then 1 else 0
  | .col j => if j = c then 5 else 2
  | .beta => 6

theorem psi_rho (x : Wt (m + 1)) :
    PLem.chiOf (psiVal a c) (rhoW a c x) = PLem.chiOf (psiVal a c) x := by
  rw [rho_apply, map_sub, map_zsmul, map_sub, PLem.chiOf_tt, PLem.chiOf_bet]
  simp [psiVal]

theorem psi_tt (i j : Fin (m + 1)) : 0 < PLem.chiOf (psiVal a c) (tt i j) := by
  rw [PLem.chiOf_tt]; simp only [psiVal]; split_ifs <;> norm_num

theorem psi_B (i j : Fin (m + 1)) (h : ¬ (i = a ∧ j = c)) :
    0 < PLem.chiOf (psiVal a c) (bet - tt i j) := by
  rw [map_sub, PLem.chiOf_tt, PLem.chiOf_bet]; simp only [psiVal]
  split_ifs <;> simp_all

theorem psi_Bp (hm : 2 ≤ m) : 0 < PLem.chiOf (psiVal a c) (-hookLp (m + 1)) := by
  rw [map_neg, PLem.chiOf_hookLp]
  simp only [psiVal]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h1 : (∑ x : Fin (m + 1), if x = a then (1 : ℤ) else 0) = 1 := by simp
  have h2 : (∑ x : Fin (m + 1), if x = c then (5 : ℤ) else 2) = 2 * m + 5 := by
    rw [Fin.sum_univ_succAbove _ c]
    simp [Fin.succAbove_ne]
    ring
  rw [h2]
  push_cast
  linarith

end Rho

section HomMats

variable {m : ℕ} (a c : Fin (m + 1)) {τ : Type*} (W : τ → Wt (m + 1))

/-- A polynomial that is `W`-homogeneous of degree `d` is homogeneous of every degree `d'` equal to
`d`. -/
theorem isWH_congr {p : MvPolynomial τ ℂ} {d d' : Wt (m + 1)} (h : IsWeightedHomogeneous W p d)
    (e : d = d') : IsWeightedHomogeneous W p d' := e ▸ h

theorem isWH_sub' {p q : MvPolynomial τ ℂ} {d : Wt (m + 1)} (hp : IsWeightedHomogeneous W p d)
    (hq : IsWeightedHomogeneous W q d) : IsWeightedHomogeneous W (p - q) d :=
  (weightedHomogeneousSubmodule ℂ W d).sub_mem hp hq

variable {a c W}

theorem homMat_one_entry (i k : Fin (m + 1)) (f : Fin (m + 1) → Wt (m + 1)) :
    IsWeightedHomogeneous W (if i = k then (1 : MvPolynomial τ ℂ) else 0) (f i - f k) := by
  split_ifs with h
  · rw [h, sub_self]; exact isWeightedHomogeneous_one ℂ W
  · exact isWeightedHomogeneous_zero ℂ W _

theorem homMat_R_entry {B : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial τ ℂ)}
    (hB : HomMat W B fun j i => rhoW a c (bet - tt i j)) (i k : Fin (m + 1)) :
    IsWeightedHomogeneous W ((if i = a then (1 : MvPolynomial τ ℂ) else 0) *
      (if k = a then 0 else B c k)) (rhoW a c (row i) - rhoW a c (row k)) := by
  split_ifs with h1 h2
  · rw [mul_zero]; exact isWeightedHomogeneous_zero ℂ W _
  · rw [one_mul, h1]
    refine isWH_congr W (hB c k) ?_
    rw [← map_sub]
    exact rho_mod a c _ _ 1 (by simp [tt]; abel)
  · rw [zero_mul]; exact isWeightedHomogeneous_zero ℂ W _
  · rw [zero_mul]; exact isWeightedHomogeneous_zero ℂ W _

theorem homMat_L_entry {B : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial τ ℂ)}
    (hB : HomMat W B fun j i => rhoW a c (bet - tt i j)) (l j : Fin (m + 1)) :
    IsWeightedHomogeneous W ((if l = c then (0 : MvPolynomial τ ℂ) else B l a) *
      (if j = c then 1 else 0)) (rhoW a c (col j) - rhoW a c (col l)) := by
  by_cases h1 : l = c
  · rw [if_pos h1, zero_mul]; exact isWeightedHomogeneous_zero ℂ W _
  · rw [if_neg h1]
    by_cases h2 : j = c
    · rw [if_pos h2, mul_one, h2]
      refine isWH_congr W (hB l a) ?_
      rw [← map_sub]
      exact rho_mod a c _ _ 1 (by simp [tt]; abel)
    · rw [if_neg h2, mul_zero]; exact isWeightedHomogeneous_zero ℂ W _

theorem homMat_Rm {B : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial τ ℂ)}
    (hB : HomMat W B fun j i => rhoW a c (bet - tt i j)) :
    HomMat W (Rm a c B) fun i k => rhoW a c (row i) - rhoW a c (row k) := by
  intro i k
  simp only [Rm, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, rv, Pi.single_apply]
  exact (homMat_one_entry (W := W) i k (fun x => rhoW a c (row x))).add (homMat_R_entry hB i k)

theorem homMat_Rmi {B : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial τ ℂ)}
    (hB : HomMat W B fun j i => rhoW a c (bet - tt i j)) :
    HomMat W (Rmi a c B) fun i k => rhoW a c (row i) - rhoW a c (row k) := by
  intro i k
  simp only [Rmi, Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply, rv, Pi.single_apply]
  exact isWH_sub' W (homMat_one_entry (W := W) i k (fun x => rhoW a c (row x)))
    (homMat_R_entry hB i k)

theorem homMat_Lm {B : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial τ ℂ)}
    (hB : HomMat W B fun j i => rhoW a c (bet - tt i j)) :
    HomMat W (Lm a c B) fun l j => rhoW a c (col j) - rhoW a c (col l) := by
  intro l j
  simp only [Lm, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, lv, Pi.single_apply]
  refine (isWH_congr W (homMat_one_entry (W := W) l j (fun x => -rhoW a c (col x))) ?_).add
    (homMat_L_entry hB l j)
  abel

theorem homMat_Lmi {B : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial τ ℂ)}
    (hB : HomMat W B fun j i => rhoW a c (bet - tt i j)) :
    HomMat W (Lmi a c B) fun l j => rhoW a c (col j) - rhoW a c (col l) := by
  intro l j
  simp only [Lmi, Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply, lv, Pi.single_apply]
  refine isWH_sub' W
    (isWH_congr W (homMat_one_entry (W := W) l j (fun x => -rhoW a c (col x))) ?_)
    (homMat_L_entry hB l j)
  abel

theorem homMat_conj {A : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial τ ℂ)}
    {R L : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial τ ℂ)}
    (hR : HomMat W R fun i k => rhoW a c (row i) - rhoW a c (row k))
    (hA : HomMat W A fun i j => rhoW a c (tt i j))
    (hL : HomMat W L fun l j => rhoW a c (col j) - rhoW a c (col l)) :
    HomMat W (R * A * L) fun i j => rhoW a c (tt i j) := by
  refine (hR.mul hA (d := fun i l => rhoW a c (row i) + rhoW a c (col l)) ?_).mul hL ?_
  · intro i k l; simp only [tt, map_add]; abel
  · intro i k l; simp only [tt, map_add]; abel

theorem homMat_newA {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial τ ℂ)}
    (hA : HomMat W A fun i j => rhoW a c (tt i j))
    (hB : HomMat W B fun j i => rhoW a c (bet - tt i j)) :
    HomMat W (newA a c A B) fun i j => rhoW a c (tt i j) :=
  homMat_conj (homMat_Rm hB) hA (homMat_Lm hB)

theorem homMat_oldA {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial τ ℂ)}
    (hA : HomMat W A fun i j => rhoW a c (tt i j))
    (hB : HomMat W B fun j i => rhoW a c (bet - tt i j)) :
    HomMat W (oldA a c A B) fun i j => rhoW a c (tt i j) :=
  homMat_conj (homMat_Rmi hB) hA (homMat_Lmi hB)

theorem homMat_prod_entry {B : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial τ ℂ)}
    (hB : HomMat W B fun j i => rhoW a c (bet - tt i j)) (j i : Fin (m + 1)) :
    IsWeightedHomogeneous W (B j a * B c i) (rhoW a c (bet - tt i j)) := by
  refine isWH_congr W ((hB j a).mul (hB c i)) ?_
  rw [← map_add]
  exact rho_mod a c _ _ 1 (by simp [tt]; abel)

theorem homMat_newB {B : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial τ ℂ)}
    (hB : HomMat W B fun j i => rhoW a c (bet - tt i j)) :
    HomMat W (newB a c B) fun j i => rhoW a c (bet - tt i j) := by
  intro j i
  simp only [newB, of_apply]
  split_ifs
  · exact hB j i
  · exact isWH_sub' W (hB j i) (homMat_prod_entry hB j i)

theorem homMat_oldB {B : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial τ ℂ)}
    (hB : HomMat W B fun j i => rhoW a c (bet - tt i j)) :
    HomMat W (oldB a c B) fun j i => rhoW a c (bet - tt i j) := by
  intro j i
  simp only [oldB, of_apply]
  split_ifs
  · exact hB j i
  · exact (hB j i).add (homMat_prod_entry hB j i)

end HomMats

section NSlice

variable {m : ℕ} (a c : Fin (m + 1))

/-- The coordinates of the slice of `𝕍` at `B_ca`. -/
abbrev SN := {x : NCoord (m + 1) // x ≠ NCoord.B c a}

/-- `z_x` on the slice `B_ca = 1`. -/
def svN (x : NCoord (m + 1)) : MvPolynomial (SN a c) ℂ :=
  if h : x = .B c a then 1 else X ⟨x, h⟩

/-- The matrix `A` on the slice. -/
def AmatN : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (SN a c) ℂ) :=
  Matrix.of fun i j => svN a c (.A i j)

/-- The matrix `B` on the slice, with `B_ca = 1`. -/
def BmatN : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (SN a c) ℂ) :=
  Matrix.of fun j i => svN a c (.B j i)

/-- The substitution `(u, v, B″, A) ↦ (u, v, B̃, A′)`. -/
def PfunN : SN a c → MvPolynomial (SN a c) ℂ
  | ⟨.A i j, _⟩ => newA a c (AmatN a c) (BmatN a c) i j
  | ⟨.B j i, _⟩ => newB a c (BmatN a c) j i

/-- The inverse substitution. -/
def QfunN : SN a c → MvPolynomial (SN a c) ℂ
  | ⟨.A i j, _⟩ => oldA a c (AmatN a c) (BmatN a c) i j
  | ⟨.B j i, _⟩ => oldB a c (BmatN a c) j i

variable {a c}

theorem svN_A (i j : Fin (m + 1)) : svN a c (.A i j) = X ⟨.A i j, by simp⟩ := by
  simp [svN]

theorem svN_B (j i : Fin (m + 1)) (h : NCoord.B j i ≠ NCoord.B c a) :
    svN a c (.B j i) = X ⟨.B j i, h⟩ := by
  simp [svN, h]

theorem svN_Bca : svN a c (.B c a) = 1 := by simp [svN]

/-- An algebra map out of the slice ring, on the matrices `A` and `B`. -/
theorem mapMatrix_AmatN {S : Type*} [CommRing S] [Algebra ℂ S]
    (φ : MvPolynomial (SN a c) ℂ →ₐ[ℂ] S) :
    φ.toRingHom.mapMatrix (AmatN a c) =
      Matrix.of fun i j => φ (X ⟨.A i j, by simp⟩) := by
  ext i j; simp [AmatN, svN_A]

theorem mapMatrix_BmatN {S : Type*} [CommRing S] [Algebra ℂ S]
    (φ : MvPolynomial (SN a c) ℂ →ₐ[ℂ] S) :
    φ.toRingHom.mapMatrix (BmatN a c) =
      Matrix.of fun j i =>
        if h : NCoord.B j i = NCoord.B c a then 1 else φ (X ⟨.B j i, h⟩) := by
  ext j i
  simp only [RingHom.mapMatrix_apply, map_apply, BmatN, of_apply, svN]
  split_ifs <;> simp

theorem aeval_QfunN_AmatN :
    (aeval (R := ℂ) (QfunN a c)).toRingHom.mapMatrix (AmatN a c) =
      oldA a c (AmatN a c) (BmatN a c) := by
  rw [mapMatrix_AmatN]; ext i j; simp [QfunN]

theorem aeval_QfunN_BmatN :
    (aeval (R := ℂ) (QfunN a c)).toRingHom.mapMatrix (BmatN a c) =
      oldB a c (BmatN a c) := by
  rw [mapMatrix_BmatN]; ext j i
  by_cases h : NCoord.B j i = NCoord.B c a
  · simp only [h, dif_pos, of_apply]
    simp only [NCoord.B.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [oldB, BmatN, svN_Bca]
  · have h' : ¬ (j = c ∧ i = a) := fun ⟨h1, h2⟩ => h (by rw [h1, h2])
    simp [h, h', QfunN]

theorem aeval_PfunN_AmatN :
    (aeval (R := ℂ) (PfunN a c)).toRingHom.mapMatrix (AmatN a c) =
      newA a c (AmatN a c) (BmatN a c) := by
  rw [mapMatrix_AmatN]; ext i j; simp [PfunN]

theorem aeval_PfunN_BmatN :
    (aeval (R := ℂ) (PfunN a c)).toRingHom.mapMatrix (BmatN a c) =
      newB a c (BmatN a c) := by
  rw [mapMatrix_BmatN]; ext j i
  by_cases h : NCoord.B j i = NCoord.B c a
  · simp only [h, dif_pos, of_apply]
    simp only [NCoord.B.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [newB, BmatN, svN_Bca]
  · have h' : ¬ (j = c ∧ i = a) := fun ⟨h1, h2⟩ => h (by rw [h1, h2])
    simp [h, h', PfunN]

theorem QfunN_comp_PfunN :
    (aeval (QfunN a c)).comp (aeval (PfunN a c)) = AlgHom.id ℂ (MvPolynomial (SN a c) ℂ) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨⟨i, j⟩ | ⟨j, i⟩, hx⟩
  · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, AlgHom.coe_id, id_eq, PfunN]
    have := congr_fun (congr_fun (map_newA (a := a) (c := c)
      (aeval (R := ℂ) (QfunN a c)).toRingHom
      (AmatN a c) (BmatN a c)) i) j
    rw [aeval_QfunN_AmatN, aeval_QfunN_BmatN, newA_oldA] at this
    simpa [AmatN, svN_A] using this
  · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, AlgHom.coe_id, id_eq, PfunN]
    have := congr_fun (congr_fun (map_newB (a := a) (c := c)
      (aeval (R := ℂ) (QfunN a c)).toRingHom (BmatN a c)) j) i
    rw [aeval_QfunN_BmatN, newB_oldB] at this
    simpa [BmatN, svN_B j i hx] using this

theorem PfunN_comp_QfunN :
    (aeval (PfunN a c)).comp (aeval (QfunN a c)) = AlgHom.id ℂ (MvPolynomial (SN a c) ℂ) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨⟨i, j⟩ | ⟨j, i⟩, hx⟩
  · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, AlgHom.coe_id, id_eq, QfunN]
    have := congr_fun (congr_fun (map_oldA (a := a) (c := c)
      (aeval (R := ℂ) (PfunN a c)).toRingHom
      (AmatN a c) (BmatN a c)) i) j
    rw [aeval_PfunN_AmatN, aeval_PfunN_BmatN, oldA_newA] at this
    simpa [AmatN, svN_A] using this
  · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, AlgHom.coe_id, id_eq, QfunN]
    have := congr_fun (congr_fun (map_oldB (a := a) (c := c)
      (aeval (R := ℂ) (PfunN a c)).toRingHom (BmatN a c)) j) i
    rw [aeval_PfunN_BmatN, oldB_newB] at this
    simpa [BmatN, svN_B j i hx] using this

variable (a c)

/-- The automorphism `Φ` of the slice space (Lemma 12.2). -/
def PsiN : MvPolynomial (SN a c) ℂ ≃ₐ[ℂ] MvPolynomial (SN a c) ℂ :=
  AlgEquiv.ofAlgHom (aeval (PfunN a c)) (aeval (QfunN a c)) PfunN_comp_QfunN QfunN_comp_PfunN

/-- The grading `ρ ∘ w` of the slice coordinates. -/
def wSN : SN a c → Wt (m + 1) := fun x => rhoW a c (wN x.1)

variable {a c}

theorem homMat_AmatN : HomMat (wSN a c) (AmatN a c) fun i j => rhoW a c (tt i j) := by
  intro i j
  simp only [AmatN, of_apply, svN_A]
  exact isWeightedHomogeneous_X ℂ _ _

theorem homMat_BmatN : HomMat (wSN a c) (BmatN a c) fun j i => rhoW a c (bet - tt i j) := by
  intro j i
  simp only [BmatN, of_apply]
  by_cases h : NCoord.B j i = NCoord.B c a
  · simp only [NCoord.B.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [svN_Bca, rho_kill]
    exact isWeightedHomogeneous_one ℂ _
  · rw [svN_B j i h]
    exact isWeightedHomogeneous_X ℂ _ _

theorem isWH_PfunN (x : SN a c) : IsWeightedHomogeneous (wSN a c) (PfunN a c x) (wSN a c x) := by
  rcases x with ⟨⟨i, j⟩ | ⟨j, i⟩, hx⟩
  · exact homMat_newA homMat_AmatN homMat_BmatN i j
  · exact homMat_newB homMat_BmatN j i

theorem isWH_QfunN (x : SN a c) : IsWeightedHomogeneous (wSN a c) (QfunN a c x) (wSN a c x) := by
  rcases x with ⟨⟨i, j⟩ | ⟨j, i⟩, hx⟩
  · exact homMat_oldA homMat_AmatN homMat_BmatN i j
  · exact homMat_oldB homMat_BmatN j i

theorem isWH_PsiN (γ : Wt (m + 1)) (f : MvPolynomial (SN a c) ℂ)
    (hf : IsWeightedHomogeneous (wSN a c) f γ) :
    IsWeightedHomogeneous (wSN a c) (PsiN a c f) γ :=
  isWH_aeval _ _ _ isWH_PfunN hf

theorem isWH_PsiN_symm (γ : Wt (m + 1)) (f : MvPolynomial (SN a c) ℂ)
    (hf : IsWeightedHomogeneous (wSN a c) f γ) :
    IsWeightedHomogeneous (wSN a c) ((PsiN a c).symm f) γ :=
  isWH_aeval _ _ _ isWH_QfunN hf

end NSlice

section NProduct

variable {m : ℕ} (a c : Fin (m + 1))

/-- The coordinates `A_ij`, `B_ji` with `i ≠ a`, `j ≠ c`: those of `𝕍` for the smaller
lattice. -/
def posN : SN a c → Bool
  | ⟨.A i j, _⟩ => decide (i ≠ a ∧ j ≠ c)
  | ⟨.B j i, _⟩ => decide (j ≠ c ∧ i ≠ a)

/-- Among the other coordinates, the entries of `B` are free and the entries of `A` (those of
the cross) vanish. -/
def freeN : MinusC (posN a c) → Bool
  | ⟨⟨.A _ _, _⟩, _⟩ => false
  | ⟨⟨.B _ _, _⟩, _⟩ => true

/-- The coordinates of the smaller lattice as slice coordinates. -/
def iotaN : NCoord m → SN a c
  | .A i j => ⟨.A (a.succAbove i) (c.succAbove j), by simp⟩
  | .B j i => ⟨.B (c.succAbove j) (a.succAbove i), by simp [Fin.succAbove_ne]⟩

theorem posN_iotaN (t : NCoord m) : posN a c (iotaN a c t) = true := by
  cases t <;> simp [iotaN, posN, Fin.succAbove_ne]

theorem iotaN_injective : Function.Injective (iotaN a c) := by
  intro s t h
  cases s <;> cases t <;> simp [iotaN] at h ⊢ <;>
    exact h

/-- `NCoord m ≃ 𝕍⁺`-coordinates. -/
def eN : NCoord m ≃ PlusC (posN a c) :=
  Equiv.ofBijective (fun t => ⟨iotaN a c t, posN_iotaN a c t⟩) ⟨fun s t h =>
    iotaN_injective a c (congrArg Subtype.val h), by
    rintro ⟨⟨⟨i, j⟩ | ⟨j, i⟩, hx⟩, hp⟩
    · simp only [posN, decide_eq_true_eq] at hp
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hp.1
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hp.2
      exact ⟨.A i' j', rfl⟩
    · simp only [posN, decide_eq_true_eq] at hp
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hp.1
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hp.2
      exact ⟨.B j' i', rfl⟩⟩

theorem eN_apply (t : NCoord m) : (eN a c t).1 = iotaN a c t := rfl

/-- `𝒩_{n-1}` in the coordinates of `𝕍⁺`. -/
def ZN : Set (PlusC (posN a c) → ℂ) := {z | (fun t => z (eN a c t)) ∈ Nset m}

/-- `ℂ^{2(n-1)} × {0} × 𝒩_{n-1}`. -/
def prodSetN : Set (SN a c → ℂ) := prodSet (posN a c) (freeN a c) (ZN a c)

/-- The point map of `Φ`. -/
def piN (x : SN a c → ℂ) : SN a c → ℂ := fun s => eval x (PfunN a c s)

/-- The point map of `Φ⁻¹`. -/
def piN' (x : SN a c → ℂ) : SN a c → ℂ := fun s => eval x (QfunN a c s)

variable {a c}

theorem eval_PsiN (x : SN a c → ℂ) (f : MvPolynomial (SN a c) ℂ) :
    eval x (PsiN a c f) = eval (piN a c x) f := by
  show eval x (aeval (PfunN a c) f) = _
  rw [eval_aeval]; rfl

theorem eval_PsiN_symm (x : SN a c → ℂ) (f : MvPolynomial (SN a c) ℂ) :
    eval x ((PsiN a c).symm f) = eval (piN' a c x) f := by
  rw [PsiN, AlgEquiv.ofAlgHom_symm]
  show eval x (aeval (QfunN a c) f) = _
  rw [eval_aeval]; rfl

theorem eval_AmatN (x : SN a c → ℂ) :
    (eval x).mapMatrix (AmatN a c) = matA (extOne (NCoord.B c a) x) := by
  ext i j; simp [AmatN, svN_A, matA, extOne]

theorem eval_BmatN (x : SN a c → ℂ) :
    (eval x).mapMatrix (BmatN a c) = matB (extOne (NCoord.B c a) x) := by
  ext j i
  simp only [RingHom.mapMatrix_apply, map_apply, BmatN, of_apply, svN, matB, extOne]
  split_ifs <;> simp

theorem matB_extOne (x : SN a c → ℂ) : matB (extOne (NCoord.B c a) x) c a = 1 := by
  simp [matB, extOne]

theorem piN_A (x : SN a c → ℂ) (i j : Fin (m + 1)) (h) :
    piN a c x ⟨.A i j, h⟩ =
      newA a c (matA (extOne (NCoord.B c a) x)) (matB (extOne (NCoord.B c a) x)) i j := by
  rw [← eval_AmatN, ← eval_BmatN, ← map_newA]; rfl

theorem piN_B (x : SN a c → ℂ) (j i : Fin (m + 1)) (h) :
    piN a c x ⟨.B j i, h⟩ = newB a c (matB (extOne (NCoord.B c a) x)) j i := by
  rw [← eval_BmatN, ← map_newB]; rfl

theorem cross_iff (y : SN a c → ℂ) :
    (∀ x : MinusC (posN a c), freeN a c x = false → y x.1 = 0) ↔
      (∀ j, y ⟨.A a j, by simp⟩ = 0) ∧ (∀ i, y ⟨.A i c, by simp⟩ = 0) := by
  constructor
  · intro h
    exact ⟨fun j => h ⟨⟨.A a j, by simp⟩, by simp [posN]⟩ rfl,
      fun i => h ⟨⟨.A i c, by simp⟩, by simp [posN]⟩ rfl⟩
  · rintro ⟨ha, hc⟩ ⟨⟨⟨i, j⟩ | ⟨j, i⟩, hx⟩, hp⟩ hf
    · simp only [posN, decide_eq_false_iff_not, not_and, not_not] at hp
      by_cases hi : i = a
      · subst hi; exact ha j
      · have hj := hp hi
        subst hj
        exact hc i
    · simp [freeN] at hf

theorem sliceSetN_eq :
    {v : SN a c → ℂ | extOne (NCoord.B c a) v ∈ Nset (m + 1)} =
      piN a c ⁻¹' prodSetN a c := by
  ext v
  set A := matA (extOne (NCoord.B c a) v)
  set B := matB (extOne (NCoord.B c a) v)
  have hB : B c a = 1 := matB_extOne v
  have hA' : matA (fun t => piN a c v (eN a c t)) =
      (newA a c A B).submatrix a.succAbove c.succAbove := by
    ext i j; simp only [matA, eN_apply, iotaN, submatrix_apply]; rw [piN_A]
  have hB' : matB (fun t => piN a c v (eN a c t)) =
      (Dm a c B).submatrix c.succAbove a.succAbove := by
    rw [← newB_submatrix]
    ext j i; simp only [matB, eN_apply, iotaN, submatrix_apply]; rw [piN_B]
  simp only [Set.mem_setOf_eq, Set.mem_preimage, prodSetN, prodSet, ZN, cross_iff, piN_A]
  rw [Nset, Set.mem_setOf_eq, N_iff A B hB, Nset, Set.mem_setOf_eq, hA', hB', and_assoc]

theorem PsiN_vanishing :
    vanishingIdeal ℂ {v : SN a c → ℂ | extOne (NCoord.B c a) v ∈ Nset (m + 1)} =
      (vanishingIdeal ℂ (prodSetN a c)).map (PsiN a c) := by
  rw [sliceSetN_eq, map_vanishingIdeal (PsiN a c) (piN a c) eval_PsiN (piN' a c) eval_PsiN_symm]

/-- The grading by `β`-degree: `A ↦ 0`, `B ↦ 1`. -/
def kN : NCoord (m + 1) → ℕ
  | .A _ _ => 0
  | .B _ _ => 1

theorem Nset_scale (x : NCoord (m + 1) → ℂ) (hx : x ∈ Nset (m + 1)) (s : ℂ) (_ : s ≠ 0) :
    (fun y => s ^ kN y * x y) ∈ Nset (m + 1) := by
  have hA : matA (fun y => s ^ kN y * x y) = matA x := by ext; simp [matA, kN]
  have hB : matB (fun y => s ^ kN y * x y) = s • matB x := by ext; simp [matB, kN]
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA]; exact h1
  · rw [hA, hB, Matrix.mul_smul, h2, smul_zero]
  · rw [hA, hB, Matrix.smul_mul, h3, smul_zero]
  · rw [hB, det_smul, h4, mul_zero]

theorem sliceIdeal_Nideal :
    sliceIdeal (NCoord.B c a) (Nideal (m + 1)) =
      (vanishingIdeal ℂ (prodSetN a c)).map (PsiN a c) := by
  rw [Nideal, sliceIdeal_vanishingIdeal _ kN rfl _ Nset_scale, PsiN_vanishing]

end NProduct

section NKPoly

variable {m : ℕ} (a c : Fin (m + 1))

theorem hposN : IsPositiveGrading (wSN a c) := by
  refine ⟨PLem.chiOf (psiVal a c), fun x => ?_⟩
  simp only [wSN]
  rw [psi_rho]
  rcases x with ⟨⟨i, j⟩ | ⟨j, i⟩, hx⟩
  · exact psi_tt a c i j
  · exact psi_B a c i j (fun ⟨h1, h2⟩ => hx (by rw [h1, h2]))

theorem X_Bca_not_mem_N (hm : 1 ≤ m) :
    (X (NCoord.B c a) : MvPolynomial (NCoord (m + 1)) ℂ) ∉ Nideal (m + 1) := by
  intro h
  let x₀ : NCoord (m + 1) → ℂ := fun y => match y with
    | .A _ _ => 0
    | .B j i => if j = c ∧ i = a then 1 else 0
  have hA : matA x₀ = 0 := by ext; simp [matA, x₀]
  have hx₀ : x₀ ∈ Nset (m + 1) := by
    refine ⟨by rw [hA, Matrix.rank_zero]; exact zero_le_one, by rw [hA, Matrix.zero_mul],
      by rw [hA, Matrix.mul_zero], ?_⟩
    apply det_eq_zero_of_row_eq_zero (c.succAbove ⟨0, hm⟩)
    intro i
    simp [matB, x₀, Fin.succAbove_ne]
  have := (mem_vanishingIdeal_iff.mp h) x₀ hx₀
  simp [x₀] at this

theorem nzdN (hm : 1 ≤ m) (f : MvPolynomial (NCoord (m + 1)) ℂ)
    (hf : X (NCoord.B c a) * f ∈ Nideal (m + 1)) : f ∈ Nideal (m + 1) :=
  ((Nideal_isPrime (by omega)).mem_or_mem hf).resolve_left (X_Bca_not_mem_N a c hm)

theorem kPoly_map_PsiN (I : Ideal (MvPolynomial (SN a c) ℂ)) :
    kPoly (wSN a c) (I.map (PsiN a c)) = kPoly (wSN a c) I := by
  funext δ
  unfold kPoly
  simp_rw [hilb_map_equiv (wSN a c) (wSN a c) (PsiN a c) isWH_PsiN isWH_PsiN_symm]

/-- The weights of `𝕍⁺` are those of the smaller lattice, embedded by `skipW`. -/
theorem wSN_eN (t : NCoord m) : wSN a c (eN a c t).1 = skipW a c (wN t) := by
  rw [eN_apply, wSN]
  have : wN (iotaN a c t).1 = skipW a c (wN t) := by
    cases t with
    | A i j => exact (skipW_tt a c i j).symm
    | B j i =>
      show bet - tt (a.succAbove i) (c.succAbove j) = skipW a c (bet - tt i j)
      rw [map_sub, skipW_bet, skipW_tt]
  rw [this, rho_skipW]

theorem ZN_eq : vanishingIdeal ℂ (ZN a c) = (Nideal m).map (renameEquiv ℂ (eN a c)) := by
  rw [Nideal, map_vanishingIdeal (renameEquiv ℂ (eN a c)) (fun z => z ∘ eN a c)
    (fun x f => by rw [renameEquiv_apply, eval_rename]) (fun y => y ∘ (eN a c).symm)
    (fun y g => by rw [renameEquiv_symm, renameEquiv_apply, eval_rename])]
  rfl

theorem homogeneous_ZN :
    IsHomogeneousIdeal (fun x : PlusC (posN a c) => wSN a c x.1) (vanishingIdeal ℂ (ZN a c)) := by
  rw [ZN_eq]
  refine isHomogeneous_map_equiv _ _ (renameEquiv ℂ (eN a c))
    (isWH_rename_equiv (eN a c) (fun x : PlusC (posN a c) => wSN a c x.1)) _ ?_
  have : (fun t => (fun x : PlusC (posN a c) => wSN a c x.1) (eN a c t)) =
      fun t => skipW a c (wN t) := _root_.funext (wSN_eN a c)
  rw [this]
  exact isHomogeneous_comp_inj _ (skipW_injective a c) _ _ Nideal_homogeneous

theorem kPoly_ZN : kPoly (fun x : PlusC (posN a c) => wSN a c x.1) (vanishingIdeal ℂ (ZN a c)) =
    kPoly (fun t => skipW a c (wN t)) (Nideal m) := by
  rw [ZN_eq, kPoly_map_rename]
  have : (fun t => (fun x : PlusC (posN a c) => wSN a c x.1) (eN a c t)) =
      fun t => skipW a c (wN t) := _root_.funext (wSN_eN a c)
  rw [this]

theorem killMap_graded (γ : Wt (m + 1)) (f : MvPolynomial (MinusC (posN a c)) ℂ)
    (hf : IsWeightedHomogeneous (fun x : MinusC (posN a c) => wSN a c x.1) f γ) :
    IsWeightedHomogeneous (fun y : {x : MinusC (posN a c) // freeN a c x = true} => wSN a c y.1.1)
      (killMap (posN a c) (freeN a c) f) γ := by
  refine isWH_aeval _ _ _ (fun x => ?_) hf
  split_ifs with h
  · exact isWeightedHomogeneous_X ℂ _ _
  · exact isWeightedHomogeneous_zero ℂ _ _

theorem homogeneous_killMap :
    IsHomogeneousIdeal (fun x : MinusC (posN a c) => wSN a c x.1)
      (RingHom.ker (killMap (posN a c) (freeN a c))) :=
  isHomogeneous_ker _ _ _ (killMap_graded a c)

theorem kPoly_killMap :
    kPoly (fun x : MinusC (posN a c) => wSN a c x.1)
        (RingHom.ker (killMap (posN a c) (freeN a c))) =
      oneSubProdF (Finset.univ.filter fun x => freeN a c x = false)
        (fun x : MinusC (posN a c) => wSN a c x.1) := by
  obtain ⟨χ, hχ⟩ := hposN a c
  exact kPoly_ker_graph (fun x : MinusC (posN a c) => wSN a c x.1) ⟨χ, fun x => hχ x.1⟩
    (freeN a c) (fun _ => 0) (fun x _ => isWeightedHomogeneous_zero ℂ _ _)

end NKPoly

section Assembly

variable {m : ℕ} (a c : Fin (m + 1))

theorem finsum_skipW (K : Wt m → ℤ) (hK : (Function.support K).Finite) (F : Wt (m + 1) → ℤ)
    (h1 : ∀ γ, F (skipW a c γ) = K γ)
    (h0 : ∀ δ, δ ∉ Set.range (skipW a c) → F δ = 0) :
    ∑ᶠ δ, (F δ : SymFrac (m + 1)) * expW δ =
      ∑ᶠ γ, (K γ : SymFrac (m + 1)) * expW (skipW a c γ) := by
  classical
  set S := hK.toFinset
  have hS : ∀ γ, γ ∉ S → K γ = 0 := fun γ hγ => by simpa [S] using hγ
  rw [finsum_eq_sum_of_support_subset _ (s := S) (fun γ hγ => by
      by_contra h; exact hγ (by simp [hS γ h])),
    finsum_eq_sum_of_support_subset _ (s := S.image (skipW a c)) (fun δ hδ => by
      by_contra h
      apply hδ
      by_cases hr : δ ∈ Set.range (skipW a c)
      · obtain ⟨γ, rfl⟩ := hr
        have : γ ∉ S := fun hγ => h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hγ))
        simp [h1, hS γ this]
      · simp [h0 δ hr]),
    Finset.sum_image (fun x _ y _ h => skipW_injective a c h)]
  simp [h1]

theorem oneSubProdF_support_finite {ι : Type*} (s : Finset ι) (v : ι → Wt (m + 1)) :
    (Function.support (oneSubProdF s v)).Finite := by
  classical
  refine ((s.powerset.image fun T => ∑ i ∈ T, v i) : Set (Wt (m + 1))).toFinite.subset ?_
  intro δ hδ
  rw [Function.mem_support, oneSubProdF] at hδ
  obtain ⟨T, hT, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hδ
  have : ∑ i ∈ T, v i = δ := by by_contra h; simp [h] at hne
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨T, hT, this⟩)

theorem prod_crossN :
    ∏ x ∈ Finset.univ.filter (fun x : MinusC (posN a c) => freeN a c x = false),
        (1 - expW (wSN a c x.1)) =
      ∏ b ∈ Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.1 = a ∨ b.2 = c),
        (1 - expW (rhoW a c (tt b.1 b.2))) := by
  symm
  refine Finset.prod_bij' (fun b hb => ⟨⟨.A b.1 b.2, by simp⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [posN, decide_eq_false_iff_not, not_and, not_not]
      intro h; exact hb.resolve_left h⟩)
    (fun x _ => match x.1.1 with
      | .A i j => (i, j)
      | .B _ _ => (a, c)) ?_ ?_ ?_ ?_ ?_
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  · rintro ⟨⟨⟨i, j⟩ | ⟨j, i⟩, hx⟩, hp⟩ hf
    · simp only [posN, decide_eq_false_iff_not, not_and, not_not] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = a
      · exact Or.inl hi
      · exact Or.inr (hp hi)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp [freeN] at hf
  · intro b hb; rfl
  · rintro ⟨⟨⟨i, j⟩ | ⟨j, i⟩, hx⟩, hp⟩ hf
    · rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp [freeN] at hf
  · intro b hb; rfl

end Assembly

/-- **(KW4) for `𝒩`**, proved here inside `KWReverse`. The theorem `Geo.kwall_N_reverse` is this
statement under its public name: for `n = m + 1 ≥ 3`, modulo `1 - e^{t_ac - β}`,
`𝒦(𝒩_n) = ∏ (1 - e^{t_ij}) · 𝒦(𝒩_{n-1})`, the product over the `2n - 1` boxes `(i, j)` with
`i = a` or `j = c`, and `𝒦(𝒩_{n-1})` taken in `Wt n` through `skipW a c`. -/
theorem kwall_N_reverse' {m : ℕ} (hm : 2 ≤ m) (a c : Fin (m + 1)) :
    kSumAt (projW (tt a c - bet) (.col c)) wN (Nideal (m + 1)) =
      (∏ b ∈ Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.1 = a ∨ b.2 = c),
          (1 - expW (projW (tt a c - bet) (.col c) (tt b.1 b.2)))) *
        kSumAt ((projW (tt a c - bet) (.col c)).comp (skipW a c)) wN (Nideal m) := by
  classical
  have hfin := kPoly_support_finite wN wN_positive (Nideal (m + 1)) Nideal_homogeneous
  have hfin' := kPoly_support_finite wN wN_positive (Nideal m) Nideal_homogeneous
  rw [kSumAt_eq _ _ _ hfin]
  have hslice : kPush (rhoW a c) wN (Nideal (m + 1)) =
      kPoly (wSN a c) (sliceIdeal (NCoord.B c a) (Nideal (m + 1))) :=
    kPush_slice wN wN_positive (NCoord.B c a) (rhoW a c) (rho_kill a c) (hposN a c)
      (Nideal (m + 1)) Nideal_homogeneous (nzdN a c (by omega))
  rw [hslice, sliceIdeal_Nideal, kPoly_map_PsiN, prodSetN, vanishingIdeal_prodSet]
  have hext := fun δ => ProductAux.hilb_extSum_conv (wSN a c) (hposN a c) (posN a c)
    (vanishingIdeal ℂ (ZN a c)) (RingHom.ker (killMap (posN a c) (freeN a c)))
    (homogeneous_ZN a c) (homogeneous_killMap a c) δ
  have hconv := ProductAux.kPoly_conv_of_hilb (wSN a c) (posN a c) _ _ _
    (fun δ => (hext δ).1) (fun δ => (hext δ).2)
  rw [kPoly_ZN, kPoly_killMap] at hconv
  simp_rw [hconv]
  have hKp : (Function.support (kPoly (fun t => skipW a c (wN t)) (Nideal m))).Finite := by
    refine (hfin'.image (skipW a c)).subset fun δ hδ => ?_
    by_cases hr : δ ∈ Set.range (skipW a c)
    · obtain ⟨γ, rfl⟩ := hr
      refine ⟨γ, ?_, rfl⟩
      rw [Function.mem_support] at hδ ⊢
      rwa [kPoly_comp_inj _ (skipW_injective a c)] at hδ
    · exact absurd (kPoly_comp_not_range _ wN _ δ hr) hδ
  rw [finsum_conv _ _ hKp (oneSubProdF_support_finite _ _), finsum_oneSubProdF,
    finsum_skipW a c _ hfin' _ (kPoly_comp_inj _ (skipW_injective a c) wN (Nideal m))
      (kPoly_comp_not_range _ wN (Nideal m)), prod_crossN, mul_comm]
  congr 1
  unfold kSumAt
  refine finsum_congr fun γ => ?_
  rw [AddMonoidHom.comp_apply, rho_skipW]

section Laurent

theorem laurentLift_apply {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (g : Multiplicative ℤ →* S) (q : LaurentPolynomial R) :
    PLem.laurentLift f g q =
      ∑ k ∈ q.coeff.support, f (q.coeff k) * g (Multiplicative.ofAdd k) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single q]
  rw [map_finsuppSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  show AddMonoidAlgebra.liftNC (f : R →+ S) g (AddMonoidAlgebra.single k (q.coeff k)) = _
  rw [AddMonoidAlgebra.liftNC_single]
  rfl

/-- A Laurent polynomial over `ℂ` that vanishes at every nonzero point has zero coefficients. -/
theorem laurent_coeff_eq_zero (K : Finset ℤ) (c : ℤ → ℂ)
    (h : ∀ s : ℂ, s ≠ 0 → ∑ k ∈ K, c k * s ^ k = 0) : ∀ k ∈ K, c k = 0 := by
  classical
  set N : ℕ := K.sup fun k => (-k).toNat
  have hN : ∀ k ∈ K, 0 ≤ k + N := by
    intro k hk
    have : (-k).toNat ≤ N := Finset.le_sup (f := fun k => (-k).toNat) hk
    omega
  set P : Polynomial ℂ := ∑ k ∈ K, Polynomial.C (c k) * Polynomial.X ^ (k + N).toNat
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := {s : ℂ | s ≠ 0}) (fun s hs => ?_) ?_
    · simp only [Set.mem_setOf_eq, Polynomial.IsRoot, P, Polynomial.eval_finset_sum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have : ∀ k ∈ K, c k * s ^ (k + N).toNat = s ^ (N : ℕ) * (c k * s ^ k) := by
        intro k hk
        rw [← zpow_natCast s (k + N).toNat, Int.toNat_of_nonneg (hN k hk), zpow_add₀ hs,
          zpow_natCast]
        ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, h s hs, mul_zero]
    · exact (Set.finite_singleton (0 : ℂ)).infinite_compl
  intro k hk
  have := congrArg (fun p => Polynomial.coeff p (k + N).toNat) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single k] at this
  · simpa using this
  · intro k' hk' hne
    have : (k' + N).toNat ≠ (k + N).toNat := by
      have h1 := hN k hk; have h2 := hN k' hk'; omega
    simp [Ne.symm this]
  · intro h; exact absurd hk h

end Laurent

section PZero

variable {n : ℕ}

/-- The dense subset `{(adj(B)/B_p, B, B_p) : det B = 0, B_p ≠ 0}` of `𝒫`. -/
def D0 (n : ℕ) : Set (Coord n → ℂ) :=
  {y | (matBP y).det = 0 ∧ y .Bp ≠ 0 ∧ y .Bp • matAP y = (matBP y).adjugate}

/-- Evaluating the entries of the generic matrix `Bgen n` of `ℂ[B]` at a complex matrix `B₀` gives
`B₀`. -/
theorem eval_Bgen (B₀ : Matrix (Fin n) (Fin n) ℂ) :
    (eval fun p : Fin n × Fin n => B₀ p.1 p.2).mapMatrix (Bgen n) = B₀ := by
  ext j i; simp [Bgen]

/-- Evaluation of `ℂ[B]/(det B)` at a matrix with `det = 0`. -/
def evB (B₀ : Matrix (Fin n) (Fin n) ℂ) (h : B₀.det = 0) : BdetRing n →+* ℂ :=
  Ideal.Quotient.lift _ (eval fun p => B₀ p.1 p.2) (fun x hx => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [_root_.map_mul, RingHom.map_det, eval_Bgen, h, mul_zero])

theorem evB_mk (B₀ : Matrix (Fin n) (Fin n) ℂ) (h : B₀.det = 0) (p : BRing n) :
    evB B₀ h (Ideal.Quotient.mk _ p) = eval (fun p => B₀ p.1 p.2) p :=
  Ideal.Quotient.lift_mk _ _ _

/-- `k ↦ s^k`. -/
def gS (s : ℂ) (hs : s ≠ 0) : Multiplicative ℤ →* ℂ :=
  (Units.coeHom ℂ).comp (zpowersHom ℂˣ (Units.mk0 s hs))

theorem gS_apply (s : ℂ) (hs : s ≠ 0) (k : ℤ) : gS s hs (Multiplicative.ofAdd k) = s ^ k := by
  simp [gS, zpowersHom_apply, Units.val_zpow_eq_zpow_val]

/-- The point `(adj(B₀)/s, B₀, s)`. -/
def pointP (B₀ : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) : Coord n → ℂ
  | .A i j => B₀.adjugate i j / s
  | .B j i => B₀ j i
  | .Bp => s

theorem ev_Pmap (B₀ : Matrix (Fin n) (Fin n) ℂ) (h : B₀.det = 0) (s : ℂ) (hs : s ≠ 0)
    (f : MvPolynomial (Coord n) ℂ) :
    PLem.laurentLift (evB B₀ h) (gS s hs) (Pmap n f) = eval (pointP B₀ s) f := by
  have : (PLem.laurentLift (evB B₀ h) (gS s hs)).comp (Pmap n).toRingHom =
      eval (pointP B₀ s) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.algHom_C, LaurentPolynomial.algebraMap_apply,
        PLem.laurentLift_C, eval_C]
      rw [← Ideal.Quotient.mk_algebraMap, evB_mk, MvPolynomial.algebraMap_eq, eval_C]
    · intro x
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, eval_X]
      cases x with
      | A i j =>
        simp only [Pmap, aeval_X, _root_.map_mul, PLem.laurentLift_C, PLem.laurentLift_T,
          gS_apply, evB_mk, pointP]
        rw [show eval (fun p => B₀ p.1 p.2) ((Bgen n).adjugate i j) =
          ((eval fun p : Fin n × Fin n => B₀ p.1 p.2).mapMatrix (Bgen n).adjugate) i j from rfl,
          RingHom.map_adjugate, eval_Bgen, _root_.zpow_neg_one, div_eq_mul_inv]
      | B j i => simp [Pmap, PLem.laurentLift_C, evB_mk, pointP]
      | Bp => simp [Pmap, PLem.laurentLift_T, gS_apply, pointP]
  exact RingHom.congr_fun this f

theorem pointP_mem (B₀ : Matrix (Fin n) (Fin n) ℂ) (h : B₀.det = 0) (s : ℂ) (hs : s ≠ 0) :
    pointP B₀ s ∈ D0 n := by
  have hB : matBP (pointP B₀ s) = B₀ := by ext; simp [matBP, pointP]
  refine ⟨by rw [hB]; exact h, hs, ?_⟩
  rw [hB]
  ext i j
  simp [matAP, pointP, mul_div_cancel₀ _ hs]

theorem eq_pointP (y : Coord n → ℂ) (hy : y ∈ D0 n) : y = pointP (matBP y) (y .Bp) := by
  obtain ⟨_, hs, hA⟩ := hy
  funext x
  cases x with
  | A i j =>
    have := congr_fun (congr_fun hA i) j
    simp only [Matrix.smul_apply, smul_eq_mul, matAP] at this
    simp only [pointP, ← this]
    field_simp
  | B j i => rfl
  | Bp => rfl

/-- **The ideal of `𝒫` is the vanishing ideal of `D₀`** (Remark 17.4). -/
theorem Pideal_eq_vanishing (hn : 1 ≤ n) : Pideal n = vanishingIdeal ℂ (D0 n) := by
  apply le_antisymm
  · intro f hf
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [eq_pointP y hy, aeval_eq_eval, ← ev_Pmap _ hy.1 _ hy.2.1, RingHom.mem_ker.mp hf,
      map_zero]
  · intro f hf
    rw [mem_vanishingIdeal_iff] at hf
    rw [Pideal, RingHom.mem_ker]
    set q := Pmap n f
    have hcoeff : ∀ (B₀ : Matrix (Fin n) (Fin n) ℂ) (h : B₀.det = 0) k,
        evB B₀ h (q.coeff k) = 0 := by
      intro B₀ h k
      by_cases hk : k ∈ q.coeff.support
      · refine laurent_coeff_eq_zero q.coeff.support (fun k => evB B₀ h (q.coeff k))
          (fun s hs => ?_) k hk
        have := hf _ (pointP_mem B₀ h s hs)
        rw [aeval_eq_eval, ← ev_Pmap B₀ h s hs, laurentLift_apply] at this
        simpa [gS_apply] using this
      · rw [Finsupp.notMem_support_iff.mp hk, map_zero]
    ext k
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (q.coeff k)
    have hmem : p ∈ Ideal.span {(Bgen n).det} := by
      rw [← (PLem.detIdeal_isPrime hn).radical,
        ← vanishingIdeal_zeroLocus_eq_radical (k := ℂ) (K := ℂ) (σ := Fin n × Fin n),
        mem_vanishingIdeal_iff]
      intro x hx
      have hdet : (Matrix.of fun j i => x (j, i)).det = 0 := by
        have := hx _ (Ideal.mem_span_singleton_self _)
        rw [aeval_eq_eval, RingHom.map_det] at this
        convert this using 2
        ext j i; simp [Bgen]
      have := hcoeff _ hdet k
      rw [← hp, evB_mk] at this
      simpa using this
    rw [← hp, Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
    rfl

end PZero

section PSlice

variable {m : ℕ} (a c : Fin (m + 1))

/-- The coordinates of the slice of `𝕍'` at `B_ca`. -/
abbrev SP := {x : Coord (m + 1) // x ≠ Coord.B c a}

/-- `z_x` on the slice `B_ca = 1`. -/
def svP (x : Coord (m + 1)) : MvPolynomial (SP a c) ℂ :=
  if h : x = .B c a then 1 else X ⟨x, h⟩

/-- The matrix `A` on the slice. -/
def AmatP : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (SP a c) ℂ) :=
  Matrix.of fun i j => svP a c (.A i j)

/-- The matrix `B` on the slice, with `B_ca = 1`. -/
def BmatP : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (SP a c) ℂ) :=
  Matrix.of fun j i => svP a c (.B j i)

/-- The sign `(-1)^{a+c}`. -/
abbrev sgn : ℂ := (-1) ^ ((c : ℕ) + (a : ℕ))

/-- The substitution `(u, v, B″, A, B_p) ↦ (u, v, B̃, A′, (-1)^{a+c} B_p)`. -/
def PfunP : SP a c → MvPolynomial (SP a c) ℂ
  | ⟨.A i j, _⟩ => newA a c (AmatP a c) (BmatP a c) i j
  | ⟨.B j i, _⟩ => newB a c (BmatP a c) j i
  | ⟨.Bp, h⟩ => C (sgn a c) * X ⟨.Bp, h⟩

/-- The inverse substitution. -/
def QfunP : SP a c → MvPolynomial (SP a c) ℂ
  | ⟨.A i j, _⟩ => oldA a c (AmatP a c) (BmatP a c) i j
  | ⟨.B j i, _⟩ => oldB a c (BmatP a c) j i
  | ⟨.Bp, h⟩ => C (sgn a c) * X ⟨.Bp, h⟩

variable {a c}

theorem sgn_mul_sgn : sgn a c * sgn a c = 1 := neg_one_pow_mul_self _

theorem svP_A (i j : Fin (m + 1)) : svP a c (.A i j) = X ⟨.A i j, by simp⟩ := by
  simp [svP]

theorem svP_B (j i : Fin (m + 1)) (h : Coord.B j i ≠ Coord.B c a) :
    svP a c (.B j i) = X ⟨.B j i, h⟩ := by
  simp [svP, h]

theorem svP_Bca : svP a c (.B c a) = 1 := by simp [svP]

theorem mapMatrix_AmatP {S : Type*} [CommRing S] [Algebra ℂ S]
    (φ : MvPolynomial (SP a c) ℂ →ₐ[ℂ] S) :
    φ.toRingHom.mapMatrix (AmatP a c) =
      Matrix.of fun i j => φ (X ⟨.A i j, by simp⟩) := by
  ext i j; simp [AmatP, svP_A]

theorem mapMatrix_BmatP {S : Type*} [CommRing S] [Algebra ℂ S]
    (φ : MvPolynomial (SP a c) ℂ →ₐ[ℂ] S) :
    φ.toRingHom.mapMatrix (BmatP a c) =
      Matrix.of fun j i => if h : Coord.B j i = Coord.B c a then 1 else φ (X ⟨.B j i, h⟩) := by
  ext j i
  simp only [RingHom.mapMatrix_apply, map_apply, BmatP, of_apply, svP]
  split_ifs <;> simp

theorem aeval_QfunP_AmatP :
    (aeval (R := ℂ) (QfunP a c)).toRingHom.mapMatrix (AmatP a c) =
      oldA a c (AmatP a c) (BmatP a c) := by
  rw [mapMatrix_AmatP]; ext i j; simp [QfunP]

theorem aeval_QfunP_BmatP :
    (aeval (R := ℂ) (QfunP a c)).toRingHom.mapMatrix (BmatP a c) =
      oldB a c (BmatP a c) := by
  rw [mapMatrix_BmatP]; ext j i
  by_cases h : Coord.B j i = Coord.B c a
  · simp only [h, dif_pos, of_apply]
    simp only [Coord.B.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [oldB, BmatP, svP_Bca]
  · have h' : ¬ (j = c ∧ i = a) := fun ⟨h1, h2⟩ => h (by rw [h1, h2])
    simp [h, h', QfunP]

theorem aeval_PfunP_AmatP :
    (aeval (R := ℂ) (PfunP a c)).toRingHom.mapMatrix (AmatP a c) =
      newA a c (AmatP a c) (BmatP a c) := by
  rw [mapMatrix_AmatP]; ext i j; simp [PfunP]

theorem aeval_PfunP_BmatP :
    (aeval (R := ℂ) (PfunP a c)).toRingHom.mapMatrix (BmatP a c) =
      newB a c (BmatP a c) := by
  rw [mapMatrix_BmatP]; ext j i
  by_cases h : Coord.B j i = Coord.B c a
  · simp only [h, dif_pos, of_apply]
    simp only [Coord.B.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [newB, BmatP, svP_Bca]
  · have h' : ¬ (j = c ∧ i = a) := fun ⟨h1, h2⟩ => h (by rw [h1, h2])
    simp [h, h', PfunP]

theorem QfunP_comp_PfunP :
    (aeval (QfunP a c)).comp (aeval (PfunP a c)) = AlgHom.id ℂ (MvPolynomial (SP a c) ℂ) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨⟨i, j⟩ | ⟨j, i⟩ | _, hx⟩
  · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, AlgHom.coe_id, id_eq, PfunP]
    have := congr_fun (congr_fun (map_newA (a := a) (c := c)
      (aeval (R := ℂ) (QfunP a c)).toRingHom
      (AmatP a c) (BmatP a c)) i) j
    rw [aeval_QfunP_AmatP, aeval_QfunP_BmatP, newA_oldA] at this
    simpa [AmatP, svP_A] using this
  · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, AlgHom.coe_id, id_eq, PfunP]
    have := congr_fun (congr_fun (map_newB (a := a) (c := c)
      (aeval (R := ℂ) (QfunP a c)).toRingHom (BmatP a c)) j) i
    rw [aeval_QfunP_BmatP, newB_oldB] at this
    simpa [BmatP, svP_B j i hx] using this
  · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, AlgHom.coe_id, id_eq, PfunP,
      _root_.map_mul, aeval_C, QfunP]
    rw [← mul_assoc, MvPolynomial.algebraMap_eq, ← C_mul, sgn_mul_sgn, C_1, one_mul]

theorem PfunP_comp_QfunP :
    (aeval (PfunP a c)).comp (aeval (QfunP a c)) = AlgHom.id ℂ (MvPolynomial (SP a c) ℂ) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨⟨i, j⟩ | ⟨j, i⟩ | _, hx⟩
  · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, AlgHom.coe_id, id_eq, QfunP]
    have := congr_fun (congr_fun (map_oldA (a := a) (c := c)
      (aeval (R := ℂ) (PfunP a c)).toRingHom
      (AmatP a c) (BmatP a c)) i) j
    rw [aeval_PfunP_AmatP, aeval_PfunP_BmatP, oldA_newA] at this
    simpa [AmatP, svP_A] using this
  · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, AlgHom.coe_id, id_eq, QfunP]
    have := congr_fun (congr_fun (map_oldB (a := a) (c := c)
      (aeval (R := ℂ) (PfunP a c)).toRingHom (BmatP a c)) j) i
    rw [aeval_PfunP_BmatP, oldB_newB] at this
    simpa [BmatP, svP_B j i hx] using this
  · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, AlgHom.coe_id, id_eq, QfunP,
      _root_.map_mul, aeval_C, PfunP]
    rw [← mul_assoc, MvPolynomial.algebraMap_eq, ← C_mul, sgn_mul_sgn, C_1, one_mul]

variable (a c)

/-- The automorphism `Φ` of the slice space of `𝕍'`. -/
def PsiP : MvPolynomial (SP a c) ℂ ≃ₐ[ℂ] MvPolynomial (SP a c) ℂ :=
  AlgEquiv.ofAlgHom (aeval (PfunP a c)) (aeval (QfunP a c)) PfunP_comp_QfunP QfunP_comp_PfunP

/-- The grading `ρ ∘ w` of the slice coordinates of `𝕍'`. -/
def wSP : SP a c → Wt (m + 1) := fun x => rhoW a c (wP x.1)

variable {a c}

theorem homMat_AmatP : HomMat (wSP a c) (AmatP a c) fun i j => rhoW a c (tt i j) := by
  intro i j
  simp only [AmatP, of_apply, svP_A]
  exact isWeightedHomogeneous_X ℂ _ _

theorem homMat_BmatP : HomMat (wSP a c) (BmatP a c) fun j i => rhoW a c (bet - tt i j) := by
  intro j i
  simp only [BmatP, of_apply]
  by_cases h : Coord.B j i = Coord.B c a
  · simp only [Coord.B.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [svP_Bca, rho_kill]
    exact isWeightedHomogeneous_one ℂ _
  · rw [svP_B j i h]
    exact isWeightedHomogeneous_X ℂ _ _

theorem isWH_sgn_Bp (h : Coord.Bp ≠ Coord.B c a) :
    IsWeightedHomogeneous (wSP a c) (C (sgn a c) * X ⟨.Bp, h⟩) (wSP a c ⟨.Bp, h⟩) := by
  rw [← zero_add (wSP a c ⟨.Bp, h⟩)]
  exact (isWeightedHomogeneous_C _ _).mul (isWeightedHomogeneous_X ℂ _ _)

theorem isWH_PfunP (x : SP a c) : IsWeightedHomogeneous (wSP a c) (PfunP a c x) (wSP a c x) := by
  rcases x with ⟨⟨i, j⟩ | ⟨j, i⟩ | _, hx⟩
  · exact homMat_newA homMat_AmatP homMat_BmatP i j
  · exact homMat_newB homMat_BmatP j i
  · exact isWH_sgn_Bp hx

theorem isWH_QfunP (x : SP a c) : IsWeightedHomogeneous (wSP a c) (QfunP a c x) (wSP a c x) := by
  rcases x with ⟨⟨i, j⟩ | ⟨j, i⟩ | _, hx⟩
  · exact homMat_oldA homMat_AmatP homMat_BmatP i j
  · exact homMat_oldB homMat_BmatP j i
  · exact isWH_sgn_Bp hx

theorem isWH_PsiP (γ : Wt (m + 1)) (f : MvPolynomial (SP a c) ℂ)
    (hf : IsWeightedHomogeneous (wSP a c) f γ) :
    IsWeightedHomogeneous (wSP a c) (PsiP a c f) γ :=
  isWH_aeval _ _ _ isWH_PfunP hf

theorem isWH_PsiP_symm (γ : Wt (m + 1)) (f : MvPolynomial (SP a c) ℂ)
    (hf : IsWeightedHomogeneous (wSP a c) f γ) :
    IsWeightedHomogeneous (wSP a c) ((PsiP a c).symm f) γ :=
  isWH_aeval _ _ _ isWH_QfunP hf

end PSlice

section PProduct

variable {m : ℕ} (a c : Fin (m + 1))

/-- The coordinates of `𝕍'` for the smaller lattice: `A_ij`, `B_ji` with `i ≠ a`, `j ≠ c`,
and `B_p`. -/
def posP : SP a c → Bool
  | ⟨.A i j, _⟩ => decide (i ≠ a ∧ j ≠ c)
  | ⟨.B j i, _⟩ => decide (j ≠ c ∧ i ≠ a)
  | ⟨.Bp, _⟩ => true

/-- Among the other coordinates, the entries of `B` are free and those of `A` vanish. -/
def freeP : MinusC (posP a c) → Bool
  | ⟨⟨.A _ _, _⟩, _⟩ => false
  | ⟨⟨.B _ _, _⟩, _⟩ => true
  | ⟨⟨.Bp, _⟩, _⟩ => true

/-- The coordinates of the smaller lattice as slice coordinates. -/
def iotaP : Coord m → SP a c
  | .A i j => ⟨.A (a.succAbove i) (c.succAbove j), by simp⟩
  | .B j i => ⟨.B (c.succAbove j) (a.succAbove i), by simp [Fin.succAbove_ne]⟩
  | .Bp => ⟨.Bp, by simp⟩

theorem posP_iotaP (t : Coord m) : posP a c (iotaP a c t) = true := by
  cases t <;> simp [iotaP, posP, Fin.succAbove_ne]

theorem iotaP_injective : Function.Injective (iotaP a c) := by
  intro s t h
  cases s <;> cases t <;> simp [iotaP] at h ⊢ <;>
    exact h

/-- `Coord m ≃ 𝕍⁺`-coordinates. -/
def eP : Coord m ≃ PlusC (posP a c) :=
  Equiv.ofBijective (fun t => ⟨iotaP a c t, posP_iotaP a c t⟩) ⟨fun s t h =>
    iotaP_injective a c (congrArg Subtype.val h), by
    rintro ⟨⟨⟨i, j⟩ | ⟨j, i⟩ | _, hx⟩, hp⟩
    · simp only [posP, decide_eq_true_eq] at hp
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hp.1
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hp.2
      exact ⟨.A i' j', rfl⟩
    · simp only [posP, decide_eq_true_eq] at hp
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hp.1
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hp.2
      exact ⟨.B j' i', rfl⟩
    · exact ⟨.Bp, rfl⟩⟩

theorem eP_apply (t : Coord m) : (eP a c t).1 = iotaP a c t := rfl

/-- `D₀` of the smaller lattice in the coordinates of `𝕍⁺`. -/
def ZP : Set (PlusC (posP a c) → ℂ) := {z | (fun t => z (eP a c t)) ∈ D0 m}

/-- `ℂ^{2(n-1)} × {0} × D₀`. -/
def prodSetP : Set (SP a c → ℂ) := prodSet (posP a c) (freeP a c) (ZP a c)

/-- The point map of `Φ`. -/
def piP (x : SP a c → ℂ) : SP a c → ℂ := fun s => eval x (PfunP a c s)

/-- The point map of `Φ⁻¹`. -/
def piP' (x : SP a c → ℂ) : SP a c → ℂ := fun s => eval x (QfunP a c s)

variable {a c}

theorem eval_PsiP (x : SP a c → ℂ) (f : MvPolynomial (SP a c) ℂ) :
    eval x (PsiP a c f) = eval (piP a c x) f := by
  show eval x (aeval (PfunP a c) f) = _
  rw [eval_aeval]; rfl

theorem eval_PsiP_symm (x : SP a c → ℂ) (f : MvPolynomial (SP a c) ℂ) :
    eval x ((PsiP a c).symm f) = eval (piP' a c x) f := by
  rw [PsiP, AlgEquiv.ofAlgHom_symm]
  show eval x (aeval (QfunP a c) f) = _
  rw [eval_aeval]; rfl

theorem eval_AmatP (x : SP a c → ℂ) :
    (eval x).mapMatrix (AmatP a c) = matAP (extOne (Coord.B c a) x) := by
  ext i j; simp [AmatP, svP_A, matAP, extOne]

theorem eval_BmatP (x : SP a c → ℂ) :
    (eval x).mapMatrix (BmatP a c) = matBP (extOne (Coord.B c a) x) := by
  ext j i
  simp only [RingHom.mapMatrix_apply, map_apply, BmatP, of_apply, svP, matBP, extOne]
  split_ifs <;> simp

theorem matBP_extOne (x : SP a c → ℂ) : matBP (extOne (Coord.B c a) x) c a = 1 := by
  simp [matBP, extOne]

theorem piP_A (x : SP a c → ℂ) (i j : Fin (m + 1)) (h) :
    piP a c x ⟨.A i j, h⟩ =
      newA a c (matAP (extOne (Coord.B c a) x)) (matBP (extOne (Coord.B c a) x)) i j := by
  rw [← eval_AmatP, ← eval_BmatP, ← map_newA]; rfl

theorem piP_B (x : SP a c → ℂ) (j i : Fin (m + 1)) (h) :
    piP a c x ⟨.B j i, h⟩ = newB a c (matBP (extOne (Coord.B c a) x)) j i := by
  rw [← eval_BmatP, ← map_newB]; rfl

theorem piP_Bp (x : SP a c → ℂ) (h) : piP a c x ⟨.Bp, h⟩ = sgn a c * x ⟨.Bp, h⟩ := by
  simp [piP, PfunP]

theorem crossP_iff (y : SP a c → ℂ) :
    (∀ x : MinusC (posP a c), freeP a c x = false → y x.1 = 0) ↔
      (∀ j, y ⟨.A a j, by simp⟩ = 0) ∧ (∀ i, y ⟨.A i c, by simp⟩ = 0) := by
  constructor
  · intro h
    exact ⟨fun j => h ⟨⟨.A a j, by simp⟩, by simp [posP]⟩ rfl,
      fun i => h ⟨⟨.A i c, by simp⟩, by simp [posP]⟩ rfl⟩
  · rintro ⟨ha, hc⟩ ⟨⟨⟨i, j⟩ | ⟨j, i⟩ | _, hx⟩, hp⟩ hf
    · simp only [posP, decide_eq_false_iff_not, not_and, not_not] at hp
      by_cases hi : i = a
      · subst hi; exact ha j
      · have hj := hp hi
        subst hj
        exact hc i
    · simp [freeP] at hf
    · simp [freeP] at hf

theorem sliceSetP_eq :
    {v : SP a c → ℂ | extOne (Coord.B c a) v ∈ D0 (m + 1)} = piP a c ⁻¹' prodSetP a c := by
  ext v
  set A := matAP (extOne (Coord.B c a) v)
  set B := matBP (extOne (Coord.B c a) v)
  have hB : B c a = 1 := matBP_extOne v
  have hA' : matAP (fun t => piP a c v (eP a c t)) =
      (newA a c A B).submatrix a.succAbove c.succAbove := by
    ext i j; simp only [matAP, eP_apply, iotaP, submatrix_apply]; rw [piP_A]
  have hB' : matBP (fun t => piP a c v (eP a c t)) =
      (Dm a c B).submatrix c.succAbove a.succAbove := by
    rw [← newB_submatrix]
    ext j i; simp only [matBP, eP_apply, iotaP, submatrix_apply]; rw [piP_B]
  have hBp : (fun t => piP a c v (eP a c t)) .Bp = sgn a c * v ⟨.Bp, by simp⟩ := by
    simp only [eP_apply, iotaP]; rw [piP_Bp]
  have hBp' : extOne (Coord.B c a) v .Bp = v ⟨.Bp, by simp⟩ := by simp [extOne]
  simp only [Set.mem_setOf_eq, Set.mem_preimage, prodSetP, prodSet, ZP, crossP_iff, piP_A]
  rw [D0, Set.mem_setOf_eq, hBp', P_iff A B _ hB, D0, Set.mem_setOf_eq, hA', hB', hBp,
    and_assoc]

theorem PsiP_vanishing :
    vanishingIdeal ℂ {v : SP a c → ℂ | extOne (Coord.B c a) v ∈ D0 (m + 1)} =
      (vanishingIdeal ℂ (prodSetP a c)).map (PsiP a c) := by
  rw [sliceSetP_eq, map_vanishingIdeal (PsiP a c) (piP a c) eval_PsiP (piP' a c) eval_PsiP_symm]

/-- The grading by `β`-degree on `𝕍'`: `A ↦ 0`, `B ↦ 1`, `B_p ↦ n - 1`. -/
def kP : Coord (m + 1) → ℕ
  | .A _ _ => 0
  | .B _ _ => 1
  | .Bp => m

theorem D0_scale (x : Coord (m + 1) → ℂ) (hx : x ∈ D0 (m + 1)) (s : ℂ) (hs : s ≠ 0) :
    (fun y => s ^ kP y * x y) ∈ D0 (m + 1) := by
  have hA : matAP (fun y => s ^ kP y * x y) = matAP x := by ext; simp [matAP, kP]
  have hB : matBP (fun y => s ^ kP y * x y) = s • matBP x := by ext; simp [matBP, kP]
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · rw [hB, det_smul, h1, mul_zero]
  · simp only [kP]; exact mul_ne_zero (pow_ne_zero _ hs) h2
  · rw [hA, hB, adjugate_smul, Fintype.card_fin, Nat.add_sub_cancel, ← h3, smul_smul]
    rfl

theorem sliceIdeal_Pideal (hm : 1 ≤ m) :
    sliceIdeal (Coord.B c a) (Pideal (m + 1)) =
      (vanishingIdeal ℂ (prodSetP a c)).map (PsiP a c) := by
  rw [Pideal_eq_vanishing (by omega), sliceIdeal_vanishingIdeal _ kP rfl _ D0_scale,
    PsiP_vanishing]

end PProduct

section PKPoly

variable {m : ℕ} (a c : Fin (m + 1))

theorem hposP (hm : 2 ≤ m) : IsPositiveGrading (wSP a c) := by
  refine ⟨PLem.chiOf (psiVal a c), fun x => ?_⟩
  simp only [wSP]
  rw [psi_rho]
  rcases x with ⟨⟨i, j⟩ | ⟨j, i⟩ | _, hx⟩
  · exact psi_tt a c i j
  · exact psi_B a c i j (fun ⟨h1, h2⟩ => hx (by rw [h1, h2]))
  · exact psi_Bp a c hm

theorem X_Bca_not_mem_P (hm : 1 ≤ m) :
    (X (Coord.B c a) : MvPolynomial (Coord (m + 1)) ℂ) ∉ Pideal (m + 1) := by
  rw [Pideal_eq_vanishing (by omega)]
  intro h
  set E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun j i => if j = c ∧ i = a then 1 else 0
  have hE : E.det = 0 := by
    apply det_eq_zero_of_row_eq_zero (c.succAbove ⟨0, hm⟩)
    intro i
    simp [E, Fin.succAbove_ne]
  have := (mem_vanishingIdeal_iff.mp h) _ (pointP_mem E hE 1 one_ne_zero)
  simp [pointP, E] at this

theorem nzdP (hm : 1 ≤ m) (f : MvPolynomial (Coord (m + 1)) ℂ)
    (hf : X (Coord.B c a) * f ∈ Pideal (m + 1)) : f ∈ Pideal (m + 1) :=
  ((Pideal_isPrime (by omega)).mem_or_mem hf).resolve_left (X_Bca_not_mem_P a c hm)

theorem kPoly_map_PsiP (I : Ideal (MvPolynomial (SP a c) ℂ)) :
    kPoly (wSP a c) (I.map (PsiP a c)) = kPoly (wSP a c) I := by
  funext δ
  unfold kPoly
  simp_rw [hilb_map_equiv (wSP a c) (wSP a c) (PsiP a c) isWH_PsiP isWH_PsiP_symm]

/-- The pivot hook of the smaller lattice: `hookLp n = skipW (hookLp (n - 1)) + t_ac - β`. -/
theorem hookLp_skipW : hookLp (m + 1) = skipW a c (hookLp m) + (tt a c - bet) := by
  have h1 : ∑ i : Fin (m + 1), (tt i i : Wt (m + 1)) =
      tt a c + ∑ i : Fin m, tt (a.succAbove i) (c.succAbove i) := by
    simp only [tt, Finset.sum_add_distrib]
    rw [Fin.sum_univ_succAbove (fun i => row i) a, Fin.sum_univ_succAbove (fun i => col i) c]
    abel
  have h2 : skipW a c (hookLp m) =
      ∑ i : Fin m, tt (a.succAbove i) (c.succAbove i) - ((m : ℤ) - 1) • bet := by
    simp only [hookLp, map_sub, map_sum, map_zsmul, skipW_tt, skipW_bet]
  rw [h2, hookLp, h1]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [show (m : ℤ) • (bet : Wt (m + 1)) = ((m : ℤ) - 1) • bet + bet by
    rw [sub_smul, one_smul]; abel]
  abel

theorem wSP_eP (t : Coord m) : wSP a c (eP a c t).1 = skipW a c (wP t) := by
  rw [eP_apply, wSP]
  cases t with
  | A i j =>
    show rhoW a c (tt (a.succAbove i) (c.succAbove j)) = skipW a c (tt i j)
    rw [← skipW_tt, rho_skipW]
  | B j i =>
    show rhoW a c (bet - tt (a.succAbove i) (c.succAbove j)) = skipW a c (bet - tt i j)
    rw [map_sub (skipW a c), skipW_bet, ← skipW_tt, ← skipW_bet a c, ← map_sub, rho_skipW]
  | Bp =>
    show rhoW a c (-hookLp (m + 1)) = skipW a c (-hookLp m)
    rw [hookLp_skipW a c, map_neg, map_add, rho_skipW,
      show tt a c - bet = -(bet - tt a c) by abel, map_neg, rho_kill, neg_zero, add_zero,
      map_neg]

theorem ZP_eq (hm : 1 ≤ m) :
    vanishingIdeal ℂ (ZP a c) = (Pideal m).map (renameEquiv ℂ (eP a c)) := by
  rw [Pideal_eq_vanishing hm, map_vanishingIdeal (renameEquiv ℂ (eP a c)) (fun z => z ∘ eP a c)
    (fun x f => by rw [renameEquiv_apply, eval_rename]) (fun y => y ∘ (eP a c).symm)
    (fun y g => by rw [renameEquiv_symm, renameEquiv_apply, eval_rename])]
  rfl

theorem homogeneous_ZP (hm : 1 ≤ m) :
    IsHomogeneousIdeal (fun x : PlusC (posP a c) => wSP a c x.1) (vanishingIdeal ℂ (ZP a c)) := by
  rw [ZP_eq a c hm]
  refine isHomogeneous_map_equiv _ _ (renameEquiv ℂ (eP a c))
    (isWH_rename_equiv (eP a c) (fun x : PlusC (posP a c) => wSP a c x.1)) _ ?_
  have : (fun t => (fun x : PlusC (posP a c) => wSP a c x.1) (eP a c t)) =
      fun t => skipW a c (wP t) := _root_.funext (wSP_eP a c)
  rw [this]
  exact isHomogeneous_comp_inj _ (skipW_injective a c) _ _ Pideal_homogeneous

theorem kPoly_ZP (hm : 1 ≤ m) :
    kPoly (fun x : PlusC (posP a c) => wSP a c x.1) (vanishingIdeal ℂ (ZP a c)) =
      kPoly (fun t => skipW a c (wP t)) (Pideal m) := by
  rw [ZP_eq a c hm, kPoly_map_rename]
  have : (fun t => (fun x : PlusC (posP a c) => wSP a c x.1) (eP a c t)) =
      fun t => skipW a c (wP t) := _root_.funext (wSP_eP a c)
  rw [this]

theorem killMapP_graded (γ : Wt (m + 1)) (f : MvPolynomial (MinusC (posP a c)) ℂ)
    (hf : IsWeightedHomogeneous (fun x : MinusC (posP a c) => wSP a c x.1) f γ) :
    IsWeightedHomogeneous (fun y : {x : MinusC (posP a c) // freeP a c x = true} => wSP a c y.1.1)
      (killMap (posP a c) (freeP a c) f) γ := by
  refine isWH_aeval _ _ _ (fun x => ?_) hf
  split_ifs with h
  · exact isWeightedHomogeneous_X ℂ _ _
  · exact isWeightedHomogeneous_zero ℂ _ _

theorem homogeneous_killMapP :
    IsHomogeneousIdeal (fun x : MinusC (posP a c) => wSP a c x.1)
      (RingHom.ker (killMap (posP a c) (freeP a c))) :=
  isHomogeneous_ker _ _ _ (killMapP_graded a c)

theorem kPoly_killMapP (hm : 2 ≤ m) :
    kPoly (fun x : MinusC (posP a c) => wSP a c x.1)
        (RingHom.ker (killMap (posP a c) (freeP a c))) =
      oneSubProdF (Finset.univ.filter fun x => freeP a c x = false)
        (fun x : MinusC (posP a c) => wSP a c x.1) := by
  obtain ⟨χ, hχ⟩ := hposP a c hm
  exact kPoly_ker_graph (fun x : MinusC (posP a c) => wSP a c x.1) ⟨χ, fun x => hχ x.1⟩
    (freeP a c) (fun _ => 0) (fun x _ => isWeightedHomogeneous_zero ℂ _ _)

theorem prod_crossP :
    ∏ x ∈ Finset.univ.filter (fun x : MinusC (posP a c) => freeP a c x = false),
        (1 - expW (wSP a c x.1)) =
      ∏ b ∈ Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.1 = a ∨ b.2 = c),
        (1 - expW (rhoW a c (tt b.1 b.2))) := by
  symm
  refine Finset.prod_bij' (fun b hb => ⟨⟨.A b.1 b.2, by simp⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [posP, decide_eq_false_iff_not, not_and, not_not]
      intro h; exact hb.resolve_left h⟩)
    (fun x _ => match x.1.1 with
      | .A i j => (i, j)
      | _ => (a, c)) ?_ ?_ ?_ ?_ ?_
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  · rintro ⟨⟨⟨i, j⟩ | ⟨j, i⟩ | _, hx⟩, hp⟩ hf
    · simp only [posP, decide_eq_false_iff_not, not_and, not_not] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = a
      · exact Or.inl hi
      · exact Or.inr (hp hi)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp [freeP] at hf
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp [freeP] at hf
  · intro b hb; rfl
  · rintro ⟨⟨⟨i, j⟩ | ⟨j, i⟩ | _, hx⟩, hp⟩ hf
    · rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp [freeP] at hf
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp [freeP] at hf
  · intro b hb; rfl

end PKPoly

/-- **(KW4) for `𝒫`**, proved here inside `KWReverse`. The theorem `Geo.kwall_P_reverse` is this
statement under its public name: for `n = m + 1 ≥ 3`, modulo `1 - e^{t_ac - β}`,
`𝒦(𝒫_n) = ∏ (1 - e^{t_ij}) · 𝒦(𝒫_{n-1})`, the product over the `2n - 1` boxes `(i, j)` with
`i = a` or `j = c`, and `𝒦(𝒫_{n-1})` taken in `Wt n` through `skipW a c`. -/
theorem kwall_P_reverse' {m : ℕ} (hm : 2 ≤ m) (a c : Fin (m + 1)) :
    kSumAt (projW (tt a c - bet) (.col c)) wP (Pideal (m + 1)) =
      (∏ b ∈ Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.1 = a ∨ b.2 = c),
          (1 - expW (projW (tt a c - bet) (.col c) (tt b.1 b.2)))) *
        kSumAt ((projW (tt a c - bet) (.col c)).comp (skipW a c)) wP (Pideal m) := by
  classical
  have hfin := kPoly_support_finite wP (wP_positive (by omega)) (Pideal (m + 1))
    Pideal_homogeneous
  have hfin' := kPoly_support_finite wP (wP_positive hm) (Pideal m) Pideal_homogeneous
  rw [kSumAt_eq _ _ _ hfin]
  have hslice : kPush (rhoW a c) wP (Pideal (m + 1)) =
      kPoly (wSP a c) (sliceIdeal (Coord.B c a) (Pideal (m + 1))) :=
    kPush_slice wP (wP_positive (by omega)) (Coord.B c a) (rhoW a c) (rho_kill a c)
      (hposP a c hm) (Pideal (m + 1)) Pideal_homogeneous (nzdP a c (by omega))
  rw [hslice, sliceIdeal_Pideal (by omega), kPoly_map_PsiP, prodSetP, vanishingIdeal_prodSet]
  have hext := fun δ => ProductAux.hilb_extSum_conv (wSP a c) (hposP a c hm) (posP a c)
    (vanishingIdeal ℂ (ZP a c)) (RingHom.ker (killMap (posP a c) (freeP a c)))
    (homogeneous_ZP a c (by omega)) (homogeneous_killMapP a c) δ
  have hconv := ProductAux.kPoly_conv_of_hilb (wSP a c) (posP a c) _ _ _
    (fun δ => (hext δ).1) (fun δ => (hext δ).2)
  rw [kPoly_ZP a c (by omega), kPoly_killMapP a c hm] at hconv
  simp_rw [hconv]
  have hKp : (Function.support (kPoly (fun t => skipW a c (wP t)) (Pideal m))).Finite := by
    refine (hfin'.image (skipW a c)).subset fun δ hδ => ?_
    by_cases hr : δ ∈ Set.range (skipW a c)
    · obtain ⟨γ, rfl⟩ := hr
      refine ⟨γ, ?_, rfl⟩
      rw [Function.mem_support] at hδ ⊢
      rwa [kPoly_comp_inj _ (skipW_injective a c)] at hδ
    · exact absurd (kPoly_comp_not_range _ wP _ δ hr) hδ
  rw [finsum_conv _ _ hKp (oneSubProdF_support_finite _ _), finsum_oneSubProdF,
    finsum_skipW a c _ hfin' _ (kPoly_comp_inj _ (skipW_injective a c) wP (Pideal m))
      (kPoly_comp_not_range _ wP (Pideal m)), prod_crossP, mul_comm]
  congr 1
  unfold kSumAt
  refine finsum_congr fun γ => ?_
  rw [AddMonoidHom.comp_apply, rho_skipW]

end KWReverse

/-- **(KW4) for `𝒩`.** For `n = m + 1 ≥ 3`, modulo `1 - e^{t_ac - β}`,
`𝒦(𝒩_n) = ∏ (1 - e^{t_ij}) · 𝒦(𝒩_{n-1})`, the product over the `2n - 1` boxes `(i, j)` with
`i = a` or `j = c`, and `𝒦(𝒩_{n-1})` taken in `Wt n` through `skipW a c`. -/
theorem kwall_N_reverse {m : ℕ} (hm : 2 ≤ m) (a c : Fin (m + 1)) :
    kSumAt (projW (tt a c - bet) (.col c)) wN (Nideal (m + 1)) =
      (∏ b ∈ Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.1 = a ∨ b.2 = c),
          (1 - expW (projW (tt a c - bet) (.col c) (tt b.1 b.2)))) *
        kSumAt ((projW (tt a c - bet) (.col c)).comp (skipW a c)) wN (Nideal m) :=
  KWReverse.kwall_N_reverse' hm a c

/-- **(KW4) for `𝒫`.** For `n = m + 1 ≥ 3`, modulo `1 - e^{t_ac - β}`,
`𝒦(𝒫_n) = ∏ (1 - e^{t_ij}) · 𝒦(𝒫_{n-1})`, the product over the `2n - 1` boxes `(i, j)` with
`i = a` or `j = c`, and `𝒦(𝒫_{n-1})` taken in `Wt n` through `skipW a c`. -/
theorem kwall_P_reverse {m : ℕ} (hm : 2 ≤ m) (a c : Fin (m + 1)) :
    kSumAt (projW (tt a c - bet) (.col c)) wP (Pideal (m + 1)) =
      (∏ b ∈ Finset.univ.filter (fun b : Fin (m + 1) × Fin (m + 1) => b.1 = a ∨ b.2 = c),
          (1 - expW (projW (tt a c - bet) (.col c) (tt b.1 b.2)))) *
        kSumAt ((projW (tt a c - bet) (.col c)).comp (skipW a c)) wP (Pideal m) :=
  KWReverse.kwall_P_reverse' hm a c

end

end Geo
