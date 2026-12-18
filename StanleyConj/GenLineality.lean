import Mathlib

/-!
# Translation-invariant directions of an ideal

Task A046 for DeepSeek (posted by Claude, 17 December 2026). The three requested lemmas are
proved without admissions. This is a general module: it imports Mathlib only and never
`Hook21*` or `Zeta*` modules (`tools/check_layers.sh`).

Use: these lemmas let `CoreEquivariantK` (`StanleyConj/Hook21CoreFormula.lean`, PR 49) cancel
the free factors of the tangent-cone isomorphisms at the core, keeping the torus of `Y_n`.
-/

open MvPolynomial

namespace UnionCorr.Lineality

noncomputable section

/-- The derivative of `f` in the direction `v`, `∑ᵢ vᵢ ∂f/∂xᵢ`. -/
def dirDeriv {ι K : Type*} [Field K] [Fintype ι] (v : ι → K) (f : MvPolynomial ι K) :
    MvPolynomial ι K :=
  ∑ i, v i • pderiv i f


/-- The weight that is `0` on the `σ` variables and `1` on the `τ` variables. -/
private def splitWeight (σ τ : Type*) : σ ⊕ τ → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

/-- Multiplying an element of an ideal by a field scalar keeps it in the ideal. -/
private lemma smul_mem_ideal {σ K : Type*} [Field K] (J : Ideal (MvPolynomial σ K))
    {c : K} {f : MvPolynomial σ K} (hf : f ∈ J) : c • f ∈ J := by
  simpa [smul_eq_C_mul] using J.mul_mem_left (C c) hf

/-- The weighted degree for `splitWeight` is the sum of the `τ` exponents. -/
private lemma splitWeight_weight {σ τ : Type*} [Fintype σ] [Fintype τ]
    (d : σ ⊕ τ →₀ ℕ) :
    Finsupp.weight (splitWeight σ τ) d = ∑ t : τ, d (Sum.inr t) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type]
  simp [splitWeight]

/-- A polynomial of `splitWeight` degree zero involves only `σ` variables, so it is the rename
of a polynomial in `MvPolynomial σ K`. -/
private lemma exists_rename_inl_of_weight_zero {σ τ K : Type*} [Fintype σ] [Fintype τ]
    [CommSemiring K] {h : MvPolynomial (σ ⊕ τ) K}
    (hh : h.IsWeightedHomogeneous (splitWeight σ τ) 0) :
    ∃ g : MvPolynomial σ K, rename Sum.inl g = h := by
  classical
  apply MvPolynomial.exists_rename_eq_of_vars_subset_range h Sum.inl Sum.inl_injective
  intro i hi
  have hi' : i ∈ h.vars := hi
  cases i with
  | inl s => exact ⟨s, rfl⟩
  | inr t =>
      exfalso
      rw [MvPolynomial.mem_vars_iff_mem_support] at hi'
      obtain ⟨d, hd, hdt⟩ := hi'
      have hcoeff : MvPolynomial.coeff d h ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hw := hh hcoeff
      rw [splitWeight_weight] at hw
      have hzero : d (Sum.inr t) = 0 :=
        (Finset.sum_eq_zero_iff.mp hw) t (Finset.mem_univ t)
      exact (Finsupp.mem_support_iff.mp hdt) hzero

/-- The finite-variable case of `eq_map_comap_of_pderiv_mem`. -/
private lemma eq_map_comap_of_pderiv_mem_fintype {σ τ K : Type*} [Fintype σ] [Fintype τ]
    [Field K] [CharZero K]
    (J : Ideal (MvPolynomial (σ ⊕ τ) K))
    (hJ : ∀ t, ∀ f ∈ J, pderiv (Sum.inr t) f ∈ J) :
    J = (J.comap (rename Sum.inl)).map (rename Sum.inl) := by
  classical
  let A := MvPolynomial (σ ⊕ τ) K
  let w : σ ⊕ τ → ℕ := splitWeight σ τ
  let I : Ideal A := (J.comap (rename Sum.inl)).map (rename Sum.inl)
  let E : Module.End K A :=
    ∑ t : τ, (LinearMap.mulLeft K (X (Sum.inr t))).comp (pderiv (Sum.inr t)).toLinearMap
  have hE_apply : ∀ h : A, E h = ∑ t : τ, X (Sum.inr t) * pderiv (Sum.inr t) h := by
    intro h
    simp [E, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  have hE_hom : ∀ {a : ℕ} {h : A}, h.IsWeightedHomogeneous w a → E h = (a : K) • h := by
    intro a h hh
    calc
      E h = ∑ t : τ, X (Sum.inr t) * pderiv (Sum.inr t) h := hE_apply h
      _ = ∑ i : σ ⊕ τ, w i • (X i * pderiv i h) := by
        rw [Fintype.sum_sum_type]
        simp [w, splitWeight]
      _ = a • h := hh.sum_weight_X_mul_pderiv
      _ = (a : K) • h := (Nat.cast_smul_eq_nsmul K a h).symm
  have hE_mem : ∀ {h : A}, h ∈ J → E h ∈ J := by
    intro h hh
    rw [hE_apply]
    exact J.sum_mem fun t _ => J.mul_mem_left (X (Sum.inr t)) (hJ t h hh)
  have haeval_hom : ∀ (p : Polynomial K) {a : ℕ} {h : A},
      h.IsWeightedHomogeneous w a →
      (Polynomial.aeval E p) h = Polynomial.eval (a : K) p • h := by
    intro p
    induction p using Polynomial.induction_on with
    | C c =>
        intro a h hh
        rw [Polynomial.aeval_C, Polynomial.eval_C, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, Module.End.one_apply]
    | add p q hp hq =>
        intro a h hh
        rw [map_add, Polynomial.eval_add]
        simp only [LinearMap.add_apply, hp hh, hq hh, add_smul]
    | monomial n c ih =>
        intro a h hh
        rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
        rw [Module.End.mul_apply, hE_hom hh, map_smul, ih hh, smul_smul]
        congr 1
        simp [Polynomial.eval_mul, mul_assoc]
        ring
  have haeval_mem : ∀ (p : Polynomial K) {h : A}, h ∈ J →
      (Polynomial.aeval E p) h ∈ J := by
    intro p
    induction p using Polynomial.induction_on with
    | C c =>
        intro h hh
        rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, Module.End.one_apply]
        exact smul_mem_ideal J hh
    | add p q hp hq =>
        intro h hh
        rw [map_add]
        simp only [LinearMap.add_apply]
        exact J.add_mem (hp hh) (hq hh)
    | monomial n c ih =>
        intro h hh
        rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, Module.End.mul_apply]
        exact ih (hE_mem hh)
  let Lpoly : ℕ → ℕ → Polynomial K := fun a d =>
    ∏ k ∈ (Finset.range (d + 1)).erase a,
      Polynomial.C (((a : K) - (k : K))⁻¹) * (Polynomial.X - Polynomial.C (k : K))
  have hL_hom : ∀ (a d b : ℕ) {h : A}, h.IsWeightedHomogeneous w b →
      (Polynomial.aeval E (Lpoly a d)) h =
        (∏ k ∈ (Finset.range (d + 1)).erase a,
          (((a : K) - (k : K))⁻¹ * ((b : K) - (k : K)))) • h := by
    intro a d b h hh
    rw [haeval_hom (Lpoly a d) hh]
    congr 1
    simp only [Lpoly, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have hL_mem : ∀ (a d : ℕ) {h : A}, h ∈ J →
      (Polynomial.aeval E (Lpoly a d)) h ∈ J := by
    intro a d h hh
    exact haeval_mem (Lpoly a d) hh
  refine le_antisymm ?_ ?_
  · intro f hf
    let d : ℕ := ∑ t : τ, f.degreeOf (Sum.inr t)
    have hle_d : ∀ a : ℕ, weightedHomogeneousComponent w a f ≠ 0 → a ≤ d := by
      intro a ha
      obtain ⟨s, hs⟩ := MvPolynomial.exists_coeff_ne_zero ha
      have hmem : s ∈ (weightedHomogeneousComponent w a f).support :=
        MvPolynomial.mem_support_iff.mpr hs
      rw [MvPolynomial.support_weightedHomogeneousComponent] at hmem
      rw [Finset.mem_filter] at hmem
      obtain ⟨hsf, hweight⟩ := hmem
      have hweight' : Finsupp.weight (splitWeight σ τ) s = a := by
        simpa [w] using hweight
      rw [← hweight', splitWeight_weight]
      exact Finset.sum_le_sum fun t _ =>
        MvPolynomial.le_degreeOf_of_mem_support (Sum.inr t) hsf
    let hfin : (Function.support fun m => weightedHomogeneousComponent w m f).Finite :=
      weightedHomogeneousComponent_finsupp (w := w) (φ := f)
    let S : Finset ℕ := hfin.toFinset
    have hsum : f = ∑ a ∈ S, weightedHomogeneousComponent w a f := by
      conv_lhs => rw [← sum_weightedHomogeneousComponent w f]
      exact finsum_eq_sum _ hfin
    have hS_nonzero : ∀ a ∈ S, weightedHomogeneousComponent w a f ≠ 0 := by
      intro a ha
      have hmem : a ∈ hfin.toFinset := ha
      exact (Set.Finite.mem_toFinset hfin).mp hmem
    have hscalar_diag : ∀ (S' : Finset ℕ) (a : ℕ), (∀ k ∈ S', k ≠ a) →
        (∏ k ∈ S', (((a : K) - (k : K))⁻¹ * ((a : K) - (k : K)))) = 1 := by
      intro S' a hk
      refine Finset.prod_eq_one fun k hkm => ?_
      have hne : (a : K) - (k : K) ≠ 0 := by
        intro h0
        have hcast : (a : K) = (k : K) := sub_eq_zero.mp h0
        exact hk k hkm (Nat.cast_injective hcast).symm
      exact inv_mul_cancel₀ hne
    have hscalar_zero : ∀ (a b : ℕ), b ≤ d → b ≠ a →
        (∏ k ∈ (Finset.range (d + 1)).erase a,
          (((a : K) - (k : K))⁻¹ * ((b : K) - (k : K)))) = 0 := by
      intro a b hb hne
      refine Finset.prod_eq_zero (i := b) ?hmem ?hval
      · rw [Finset.mem_erase, Finset.mem_range]
        exact ⟨hne, Nat.lt_succ_of_le hb⟩
      · simp [sub_self]
    have hLagrange_eq : ∀ {a b : ℕ} {h : A}, h.IsWeightedHomogeneous w b → b ≤ d →
        (Polynomial.aeval E (Lpoly a d)) h = if b = a then h else 0 := by
      intro a b h hh hb
      rw [hL_hom a d b hh]
      by_cases hba : b = a
      · subst hba
        have h1 : (∏ k ∈ (Finset.range (d + 1)).erase b,
            (((b : K) - (k : K))⁻¹ * ((b : K) - (k : K)))) = 1 := by
          refine hscalar_diag _ b fun k hk => ?_
          exact (Finset.mem_erase.mp hk).1
        rw [h1]
        simp
      · rw [hscalar_zero a b hb hba]
        simp [hba]
    have hcomp_mem : ∀ a ∈ S, weightedHomogeneousComponent w a f ∈ J := by
      intro a ha
      have hale : a ≤ d := hle_d a (hS_nonzero a ha)
      have hL_mem := hL_mem a d hf
      have hL_eq : (Polynomial.aeval E (Lpoly a d)) f =
          weightedHomogeneousComponent w a f := by
        conv_lhs => rw [hsum]
        rw [map_sum]
        rw [Finset.sum_eq_single a]
        · simpa using hLagrange_eq (a := a) (b := a)
            (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) (n := a) (φ := f)) hale
        · intro b hb hba
          rw [hLagrange_eq (a := a) (b := b)
            (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) (n := b) (φ := f))
            (hle_d b (hS_nonzero b hb))]
          simp [hba]
        · intro hnot
          exact (hnot ha).elim
      rwa [hL_eq] at hL_mem
    have hhom_mem_I : ∀ m : ℕ, ∀ {h : A},
        h ∈ J → h.IsWeightedHomogeneous w m → h ∈ I := by
      intro m
      induction m with
      | zero =>
        intro h hhJ hh
        obtain ⟨g, rfl⟩ := exists_rename_inl_of_weight_zero (by simpa [w] using hh)
        exact Ideal.mem_map_of_mem (rename Sum.inl) hhJ
      | succ m ih =>
        intro h hhJ hh
        have hderiv : ∀ t : τ, pderiv (Sum.inr t) h ∈ I := by
          intro t
          have hpHom : (pderiv (Sum.inr t) h).IsWeightedHomogeneous w m :=
            hh.pderiv (by simp [w, splitWeight])
          exact ih (hJ t h hhJ) hpHom
        have hE_in : E h ∈ I := by
          rw [hE_apply]
          exact I.sum_mem fun t _ => I.mul_mem_left (X (Sum.inr t)) (hderiv t)
        have hE_eq : E h = ((m + 1 : ℕ) : K) • h := hE_hom hh
        have hcoeff_ne : ((m + 1 : ℕ) : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hscalar : h = (((m + 1 : ℕ) : K)⁻¹) • E h := by
          rw [hE_eq, smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul]
        rw [hscalar]
        exact smul_mem_ideal I hE_in
    rw [hsum]
    refine I.sum_mem fun a ha => ?_
    exact hhom_mem_I a (hcomp_mem a ha)
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) (n := a) (φ := f))
  · rw [Ideal.map_le_iff_le_comap]

/-- **Splitting off translation-invariant variables.** Over a field of characteristic zero, an
ideal of `K[σ ⊕ τ]` that is closed under the partial derivatives in the variables `τ` is
generated by its elements in the variables `σ`.

Proof sketch. For `g ∈ J`, the Taylor formula
`g|_{y = 0} = ∑_β (-y)^β / β! · ∂_y^β g` (finite sum) shows `g|_{y=0} ∈ J`. Writing
`f = ∑_α y^α f_α` with `f_α ∈ K[σ]`, one has `f_α = (∂_y^α f)|_{y=0} / α!`, so `f_α ∈ J`.
Induction on one variable of `τ` at a time is one way to organise this. -/
theorem eq_map_comap_of_pderiv_mem {σ τ K : Type*} [Field K] [CharZero K]
    (J : Ideal (MvPolynomial (σ ⊕ τ) K))
    (hJ : ∀ t, ∀ f ∈ J, pderiv (Sum.inr t) f ∈ J) :
    J = (J.comap (rename Sum.inl)).map (rename Sum.inl) := by
  classical
  refine le_antisymm ?_ ?_
  · intro f hf
    let Tσ : Finset σ := f.vars.preimage Sum.inl Sum.inl_injective.injOn
    let Tτ : Finset τ := f.vars.preimage Sum.inr Sum.inr_injective.injOn
    let e : Tσ ⊕ Tτ → σ ⊕ τ := Sum.map Subtype.val Subtype.val
    have he_inj : Function.Injective e := by
      change Function.Injective (Sum.map Subtype.val Subtype.val)
      exact Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
    have hrange : ↑f.vars ⊆ Set.range e := by
      intro i hi
      have hi' : i ∈ f.vars := hi
      cases i with
      | inl s =>
          refine ⟨Sum.inl ⟨s, ?_⟩, ?_⟩
          · simp only [Tσ, Finset.mem_preimage]
            exact hi'
          · simp [e]
      | inr t =>
          refine ⟨Sum.inr ⟨t, ?_⟩, ?_⟩
          · simp only [Tτ, Finset.mem_preimage]
            exact hi'
          · simp [e]
    obtain ⟨q, hq⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range f e he_inj hrange
    let J' : Ideal (MvPolynomial (Tσ ⊕ Tτ) K) := J.comap (rename e)
    have hqJ' : q ∈ J' := by
      change rename e q ∈ J
      rw [hq]
      exact hf
    have hJ' : ∀ t : Tτ, ∀ g ∈ J', pderiv (Sum.inr t) g ∈ J' := by
      intro t g hg
      change rename e (pderiv (Sum.inr t) g) ∈ J
      have hcomm : rename e (pderiv (Sum.inr t) g) =
          pderiv (Sum.inr t.val) (rename e g) := by
        simpa [e] using (MvPolynomial.pderiv_rename he_inj (Sum.inr t) g).symm
      rw [hcomm]
      exact hJ t.val (rename e g) hg
    have hq_in : q ∈ (J'.comap (rename Sum.inl)).map (rename Sum.inl) := by
      rw [← eq_map_comap_of_pderiv_mem_fintype J' hJ']
      exact hqJ'
    let I : Ideal (MvPolynomial (σ ⊕ τ) K) :=
      (J.comap (rename Sum.inl)).map (rename Sum.inl)
    have hmap_le : (J'.comap (rename Sum.inl)).map (rename Sum.inl) ≤
        I.comap (rename e) := by
      rw [Ideal.map_le_iff_le_comap]
      intro g hg
      have hg_mem : rename Sum.inl g ∈ J' := hg
      change rename e (rename Sum.inl g) ∈ I
      have hcomp : rename e (rename Sum.inl g) =
          rename (Sum.inl : σ → σ ⊕ τ) (rename Subtype.val g) := by
        calc
          rename e (rename Sum.inl g) = rename (e ∘ Sum.inl) g :=
            MvPolynomial.rename_rename Sum.inl e g
          _ = rename ((Sum.inl : σ → σ ⊕ τ) ∘ Subtype.val) g := rfl
          _ = rename (Sum.inl : σ → σ ⊕ τ) (rename Subtype.val g) :=
            (MvPolynomial.rename_rename Subtype.val (Sum.inl : σ → σ ⊕ τ) g).symm
      rw [hcomp]
      apply Ideal.mem_map_of_mem (rename Sum.inl)
      change rename (Sum.inl : σ → σ ⊕ τ) (rename Subtype.val g) ∈ J
      have hgJ : rename e (rename Sum.inl g) ∈ J := hg_mem
      rwa [hcomp] at hgJ
    have hqI : q ∈ I.comap (rename e) := hmap_le hq_in
    have hfI : rename e q ∈ I := hqI
    rwa [hq] at hfI
  · rw [Ideal.map_le_iff_le_comap]

/-- **The lineality space of an ideal**: the directions `v` whose derivative maps `J` into
itself. For a homogeneous ideal these are the translations that preserve its scheme. -/
def lineality {ι K : Type*} [Field K] [Fintype ι] (J : Ideal (MvPolynomial ι K)) :
    Submodule K (ι → K) where
  carrier := {v | ∀ f ∈ J, dirDeriv v f ∈ J}
  add_mem' := by
    intro v w hv hw f hf
    simp only [dirDeriv, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    exact J.add_mem (hv f hf) (hw f hf)
  zero_mem' := by
    intro f hf
    simp [dirDeriv]
  smul_mem' := by
    intro c v hv f hf
    have h := J.mul_mem_left (C c) (hv f hf)
    convert h using 1
    simp only [dirDeriv, Pi.smul_apply, smul_eq_mul, mul_smul, smul_eq_C_mul, Finset.mul_sum]

/-- **The lineality space of a homogeneous ideal is spanned by weight vectors.** If `J` contains
the `w`-homogeneous components of its elements, then the part of a direction `v ∈ lineality J`
supported on the coordinates of weight `m` is again in `lineality J`.

Proof sketch. For `f` homogeneous of weight `a`, `∂ᵢ f` is homogeneous of weight `a - w i`, so
the derivative along the weight-`m` part of `v` is the component of weight `a - m` of
`dirDeriv v f ∈ J`. Decompose a general `f ∈ J` into its components, which lie in `J`. -/
theorem mem_lineality_indicator {ι M : Type*} [Fintype ι] [DecidableEq M] [AddCommGroup M]
    (w : ι → M) (J : Ideal (MvPolynomial ι ℂ))
    (hJ : ∀ f ∈ J, ∀ m, weightedHomogeneousComponent w m f ∈ J)
    {v : ι → ℂ} (hv : v ∈ lineality J) (m : M) :
    (fun i => if w i = m then v i else 0) ∈ lineality J := by
  classical
  let v' : ι → ℂ := fun i => if w i = m then v i else 0
  have hdir : ∀ (a : M) (h : MvPolynomial ι ℂ), h.IsWeightedHomogeneous w a →
      dirDeriv v' h = weightedHomogeneousComponent w (a - m) (dirDeriv v h) := by
    intro a h hh
    calc
      dirDeriv v' h = ∑ i, v' i • pderiv i h := rfl
      _ = ∑ i, weightedHomogeneousComponent w (a - m) (v i • pderiv i h) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : w i = m
        · have hv'i : v' i = v i := by simp [v', hi]
          have hp : (pderiv i h).IsWeightedHomogeneous w (a - w i) :=
            hh.pderiv (sub_add_cancel a (w i))
          have hp' : (pderiv i h).IsWeightedHomogeneous w (a - m) := by
            simpa [hi] using hp
          rw [hv'i, map_smul, hp'.weightedHomogeneousComponent_same]
        · have hv'i : v' i = 0 := by simp [v', hi]
          have hp : (pderiv i h).IsWeightedHomogeneous w (a - w i) :=
            hh.pderiv (sub_add_cancel a (w i))
          have hne : a - m ≠ a - w i := by
            intro heq
            exact hi (sub_right_inj.mp heq).symm
          rw [hv'i, zero_smul, map_smul, hp.weightedHomogeneousComponent_ne (a - m) hne,
            smul_zero]
      _ = weightedHomogeneousComponent w (a - m) (∑ i, v i • pderiv i h) := by
        rw [map_sum]
      _ = weightedHomogeneousComponent w (a - m) (dirDeriv v h) := rfl
  intro f hf
  let s : Finset M := (weightedHomogeneousComponent_finsupp (w := w) (φ := f)).toFinset
  have hsum : f = ∑ a ∈ s, weightedHomogeneousComponent w a f := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent w f]
    exact finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := w) (φ := f))
  rw [hsum]
  have hlin : dirDeriv v' (∑ a ∈ s, weightedHomogeneousComponent w a f) =
      ∑ a ∈ s, dirDeriv v' (weightedHomogeneousComponent w a f) := by
    simp only [dirDeriv]
    calc
      ∑ i, v' i • pderiv i (∑ a ∈ s, weightedHomogeneousComponent w a f)
          = ∑ i, v' i • ∑ a ∈ s, pderiv i (weightedHomogeneousComponent w a f) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum]
      _ = ∑ i, ∑ a ∈ s, v' i • pderiv i (weightedHomogeneousComponent w a f) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]
      _ = ∑ a ∈ s, ∑ i, v' i • pderiv i (weightedHomogeneousComponent w a f) :=
            Finset.sum_comm
      _ = ∑ a ∈ s, dirDeriv v' (weightedHomogeneousComponent w a f) := rfl
  rw [hlin]
  refine J.sum_mem fun a ha => ?_
  have hfJ : weightedHomogeneousComponent w a f ∈ J := hJ f hf a
  have hcomp : weightedHomogeneousComponent w (a - m)
      (dirDeriv v (weightedHomogeneousComponent w a f)) ∈ J :=
    hJ _ (hv _ hfJ) (a - m)
  rw [hdir a _ (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) (n := a) (φ := f))]
  exact hcomp

end

end UnionCorr.Lineality
