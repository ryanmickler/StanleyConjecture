import StanleyConj.GenKTTInfLinear

/-!
# Horizontal weights of differentials on infinitesimal families

Suppose that scaling the variables by given integer weights preserves the relation of an
`InfMap`. `Differential.weight` proves that the image of each variable under the differential
agrees, modulo the tangent cone ideal of the source, with a linear form of the prescribed weight.
`GenKTTDisjointHorizontal.lean` applies this to the horizontal scaling in §6 of
`notes/geometric_ktt/horn_separation.md`.

The proof evaluates the differential on the universal family of order two. There the value of
each variable is multiplied by a power of the scaling parameter. The functions `c ↦ c ^ k` on ℂˣ
are linearly independent for different integers `k`, so this value comes from one weight
component of the differential. The argument allows coefficients in the coordinate ring of that
family, which may have nilpotent elements.
-/

noncomputable section

namespace UnionCorr.KTT.InfMap
open MvPolynomial StairTC StairTC.FreeAux

variable {σ τ R : Type} [CommRing R] [Algebra ℂ R]

/-- The character `c ↦ c ^ k` of ℂˣ, for any integer `k`. -/
private def powerChar (k : ℤ) : ℂˣ →* ℂ where
  toFun c := ↑(c ^ k)
  map_one' := by simp
  map_mul' a b := by rw [mul_zpow, Units.val_mul]

/-- The characters `c ↦ c ^ k` for different integers `k` are linearly independent. Their values
at `c = 2` are pairwise different. -/
private theorem powerChar_independent :
    LinearIndependent ℂ (fun k : ℤ => (powerChar k : ℂˣ → ℂ)) := by
  apply (linearIndependent_monoidHom ℂˣ ℂ).comp powerChar
  intro k l he
  have h := congrArg (fun f : ℂˣ →* ℂ => ‖f (Units.mk0 2 two_ne_zero)‖) he
  simp only [powerChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_zpow_eq_zpow_val,
    Units.val_mk0, norm_zpow] at h
  rw [show ‖(2 : ℂ)‖ = 2 by simp] at h
  exact zpow_right_injective₀ two_pos (by norm_num) h

/-- A finite character sum with coefficients in a complex vector space
has uniquely determined coefficients. Apply linear functionals so the
coefficient ring of the infinitesimal family can have nilpotents. -/
private theorem powerChar_coeff {V : Type} [AddCommGroup V] [Module ℂ V]
    {s : Finset ℤ} {m : ℤ} (hm : m ∈ s) (f : ℤ → V) (y : V)
    (h : ∀ c : ℂˣ, ∑ k ∈ s, powerChar k c • f k = powerChar m c • y) :
    f m = y := by
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun φ => ?_
  let g (k : ℤ) := φ (f k) - if k = m then φ y else 0
  have hg : ∑ k ∈ s, g k • (powerChar k : ℂˣ → ℂ) = 0 := by
    funext c
    have hs := congrArg φ (h c)
    simp only [map_sum, map_smul, smul_eq_mul] at hs
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, g,
      sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left hm]
    simpa only [mul_comm] using sub_eq_zero.mpr hs
  simpa [g] using linearIndependent_iff'.mp powerChar_independent s g hg m hm

/-- Evaluating a weight-`k` polynomial on the scaled tuple multiplies its
value by the character of weight `k` over any complex algebra. -/
private theorem aeval_scaled (v : σ → ℤ) (c : ℂˣ) (x : σ → R)
    {k : ℤ} {f : MvPolynomial σ ℂ} (hf : f.IsWeightedHomogeneous v k) :
    aeval (fun i => algebraMap ℂ R (↑(c ^ v i) : ℂ) * x i) f = powerChar k c • aeval x f := by
  rw [Algebra.smul_def]
  change _ = algebraMap ℂ R (↑(c ^ k) : ℂ) * aeval x f
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq, mul_add]
  | monomial d r hd =>
    have he : ∏ i ∈ d.support, (algebraMap ℂ R (↑(c ^ v i) : ℂ)) ^ d i =
        algebraMap ℂ R (↑(c ^ k) : ℂ) := by
      rw [← hd, Finsupp.weight_apply, Finsupp.sum]
      induction d.support using Finset.cons_induction with
      | empty => simp
      | cons i s _ ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add, Units.val_mul, map_mul,
          nsmul_eq_mul, mul_comm (d i : ℤ), zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
    rw [aeval_monomial, aeval_monomial]
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, he]
    ring

/-- Suppose that for every `c` in ℂˣ the value of `f` at the tuple with coordinates `c ^ v i * x
i` is `c ^ m * y`. Then the component of `f` of weight `m` has the value `y` at `x`. This
component may be zero. -/
theorem aeval_weight_component (v : σ → ℤ) (x : σ → R) (f : MvPolynomial σ ℂ)
    (m : ℤ) (y : R)
    (h : ∀ c : ℂˣ, aeval (fun i => algebraMap ℂ R (↑(c ^ v i) : ℂ) * x i) f =
      algebraMap ℂ R (↑(c ^ m) : ℂ) * y) :
    aeval x (weightedHomogeneousComponent v m f) = y := by
  have hfin := weightedHomogeneousComponent_finsupp (w := v) f
  let s := insert m hfin.toFinset
  have hs : ∑ k ∈ s, weightedHomogeneousComponent v k f = f := by
    refine (finsum_eq_sum_of_support_subset _ ?_).symm.trans (finsum_weightedHomogeneousComponent v f)
    intro k hk
    exact Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hk)
  refine powerChar_coeff (s := s) (Finset.mem_insert_self m _)
    (fun k => aeval x (weightedHomogeneousComponent v k f)) y ?_
  intro c
  rw [Algebra.smul_def (powerChar m c)]
  refine Eq.trans ?_ (h c)
  conv_rhs => rw [← hs, map_sum]
  exact Finset.sum_congr rfl fun k _ => (aeval_scaled v c x
    (weightedHomogeneousComponent_isWeightedHomogeneous k f)).symm

variable {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)} {D : InfMap I J}

/-- Suppose that all polynomials in `I` have zero constant term. A linear form that vanishes on
the universal family of order two lies in the tangent cone ideal of `I`. The set of variables may
be infinite. -/
private theorem linear_mem_cone (hI : I ≤ degGe 1)
    {f : MvPolynomial σ ℂ} (hf : f.IsHomogeneous 1)
    (he : aeval (CutRing.vars I 2) f = 0) : f ∈ tangentConeIdeal I := by
  rw [CutRing.eval_vars, Ideal.Quotient.eq_zero_iff_mem] at he
  obtain ⟨g, hg, q, hq, hgf⟩ := Submodule.mem_sup.mp he
  have hc := congrArg (homogeneousComponent 1) hgf
  rw [map_add, homogeneousComponent_eq_zero_of_mem_degGe hq, add_zero,
    homogeneousComponent_of_mem hf, ite_eq_left rfl] at hc
  rw [← hc]
  exact homogeneousComponent_mem_tangentConeIdeal I hg (hI hg)

/-- Suppose that scaling the variables of `I` by the integer weights `v` and those of `J` by the
weights `w` preserves infinitesimal families and the relation of `D`, whenever the residue kernel
has square zero. Then the image of the variable `X i` under the differential agrees, modulo the
tangent cone ideal of `I`, with a linear form that is homogeneous of weight `w i`. This form is
the component of weight `w i` of the image. -/
theorem Differential.weight (d : D.Differential) (v : σ → ℤ) (w : τ → ℤ)
    (hI : I ≤ degGe 1)
    (h : ∀ (c : ℂˣ) {R : Type} [CommRing R] [Algebra ℂ R] {r : R →ₐ[ℂ] ℂ}
      {x : σ → R} {y : τ → R}, RingHom.ker r.toRingHom ^ 2 = ⊥ →
      InfPoint I r x → InfPoint J r y → D.graph x y →
      let x' := fun i => algebraMap ℂ R (↑(c ^ v i) : ℂ) * x i
      let y' := fun i => algebraMap ℂ R (↑(c ^ w i) : ℂ) * y i
      InfPoint I r x' ∧ InfPoint J r y' ∧ D.graph x' y') (i : τ) :
    ∃ g : MvPolynomial σ ℂ, g.IsHomogeneous 1 ∧ g.IsWeightedHomogeneous v (w i) ∧
      d.L (X i) - g ∈ tangentConeIdeal I := by
  have hr := CutRing.nil hI (by decide : 0 < 2)
  have hx := CutRing.point hI (by decide : 0 < 2)
  obtain ⟨y, ⟨hy, hxy⟩, _⟩ := D.existsUnique _ ⟨2, hr⟩ _ hx
  let g := weightedHomogeneousComponent v (w i) (d.L (X i))
  have hg : g.IsHomogeneous 1 := by
    have he : homogeneousComponent 1 g = g := by
      unfold g
      rw [homogeneousComponent_comm,
        homogeneousComponent_of_mem (d.linear i), ite_eq_left rfl]
    exact he ▸ homogeneousComponent_isHomogeneous 1 g
  have he : aeval (CutRing.vars I 2) g = y i := by
    apply aeval_weight_component
    intro c
    obtain ⟨hx', hy', hxy'⟩ := h c hr hx hy hxy
    rw [d.eval hr hx' hy' hxy', aeval_X]
  refine ⟨g, hg, weightedHomogeneousComponent_mem _ _ _,
    linear_mem_cone hI ((d.linear i).sub hg) ?_⟩
  rw [map_sub, d.eval hr hx hy hxy, aeval_X, he, sub_self]

end UnionCorr.KTT.InfMap
